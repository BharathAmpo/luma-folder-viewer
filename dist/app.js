const folderInput=document.querySelector('#folderInput');
const emptyState=document.querySelector('#emptyState');
const galleryView=document.querySelector('#galleryView');
const galleryGrid=document.querySelector('#galleryGrid');
const selectedFiles = new Map();
let selectingFiles = false;
const folderList=document.querySelector('#folderList');
const sentinel=document.querySelector('#sentinel');
const lightbox=document.querySelector('#lightbox');
const pdfViewer=document.querySelector('#pdfViewer');
const pdfPages=document.querySelector('#pdfPages');
const audioPlayer=document.querySelector('#audioPlayer');
const audioElement=document.querySelector('#audioElement');
let pdfjsPromise,pdfDocument=null,pdfPageNumber=1,pdfScale=1,pdfFitMode=true,pdfRenderGeneration=0;
const pdfRenderTasks=new Set();
let mediaNameTimer=null,pdfFullscreenTimer=null,pdfFileNavTimer=null,pdfPageIndicatorTimer=null;
let images=[],filtered=[],visible=[],selectedFolder='__all',rendered=0,currentIndex=0,viewMode='grid',imageViewIndex=0;
let structureMode='flat',browsePath='',gridSize=['small','medium','large','list'].includes(localStorage.getItem('lumaGridSize'))?localStorage.getItem('lumaGridSize'):'medium';
let librarySection='all';
let selectedTypes=new Set(['image','pdf','audio','other']);
let audioOrder='ordered',audioRepeatMode='off',audioQueue=[],audioHistory=[];
let currentTrack = null;
let audioLibrary = [];
const BATCH=36,urls=new Set();
let deferredInstallPrompt=null;

const HANDLE_DB='luma-library',HANDLE_STORE='folders',HANDLE_KEY='current',CACHE_STORE='preview-cache';
const librarySources = [];
const pendingSources = [];
const SOURCES_KEY = 'librarySources';
const REFRESH_KEY = 'lumaMobileRefresh';
function openHandleDb(){return new Promise((resolve,reject)=>{const request=indexedDB.open(HANDLE_DB,2);request.onupgradeneeded=()=>{const db=request.result;if(!db.objectStoreNames.contains(HANDLE_STORE))db.createObjectStore(HANDLE_STORE);if(!db.objectStoreNames.contains(CACHE_STORE))db.createObjectStore(CACHE_STORE,{keyPath:'id'})};request.onsuccess=()=>resolve(request.result);request.onerror=()=>reject(request.error)})}
async function getFolderHandle(){const db=await openHandleDb(),handle=await new Promise((resolve,reject)=>{const request=db.transaction(HANDLE_STORE).objectStore(HANDLE_STORE).get(HANDLE_KEY);request.onsuccess=()=>resolve(request.result);request.onerror=()=>reject(request.error)});db.close();return handle}
async function getFolderFiles(){const db=await openHandleDb(),files=await new Promise((resolve,reject)=>{const request=db.transaction(HANDLE_STORE).objectStore(HANDLE_STORE).get('files');request.onsuccess=()=>resolve(request.result);request.onerror=()=>reject(request.error)});db.close();return files}
async function forgetFolderHandle(){const db=await openHandleDb();await new Promise((resolve,reject)=>{const tx=db.transaction(HANDLE_STORE,'readwrite');tx.objectStore(HANDLE_STORE).clear();tx.oncomplete=resolve;tx.onerror=()=>reject(tx.error)});db.close()}
function fileCacheKey(item){return `${item.path}|${item.size}|${item.file.lastModified||0}`}
async function readPreviewCache(){const db=await openHandleDb(),records=await new Promise((resolve,reject)=>{const request=db.transaction(CACHE_STORE).objectStore(CACHE_STORE).getAll();request.onsuccess=()=>resolve(request.result);request.onerror=()=>reject(request.error)});db.close();return records}
async function hydrateThumbnailCache(items, library){const db=await openHandleDb(),store=db.transaction(CACHE_STORE).objectStore(CACHE_STORE),records=await Promise.all(items.map(item=>new Promise((resolve,reject)=>{const request=store.get(`thumb:${fileCacheKey(item)}`);request.onsuccess=()=>resolve(request.result);request.onerror=()=>reject(request.error)})));db.close();if(images!==library)return;items.forEach((item,index)=>{const record=records[index];if(!record?.blob)return;item.thumbUrl=URL.createObjectURL(record.blob);urls.add(item.thumbUrl)})}
async function saveFolderIndex(items){if(!items.length)return;const root=items[0].root,record={id:`index:${root}`,kind:'index',root,lastUsed:Date.now(),files:items.map(item=>({path:item.path,name:item.name,folder:item.folder,relativeFolder:item.relativeFolder,size:item.size,lastModified:item.file.lastModified||0,type:item.type}))},db=await openHandleDb();await new Promise((resolve,reject)=>{const tx=db.transaction(CACHE_STORE,'readwrite');tx.objectStore(CACHE_STORE).put(record);tx.oncomplete=resolve;tx.onerror=()=>reject(tx.error)});db.close()}
async function storeThumbnail(item,blob){const db=await openHandleDb();await new Promise((resolve,reject)=>{const tx=db.transaction(CACHE_STORE,'readwrite');tx.objectStore(CACHE_STORE).put({id:`thumb:${fileCacheKey(item)}`,kind:'thumbnail',key:fileCacheKey(item),blob,lastUsed:Date.now()});tx.oncomplete=resolve;tx.onerror=()=>reject(tx.error)});db.close()}
async function makeThumbnail(item){if(item.type!=='image'||item.thumbUrl||!/^image\/(jpeg|png|webp|avif|bmp)$/i.test(item.file.type))return;let bitmap;try{bitmap=await createImageBitmap(item.file,{resizeWidth:420,resizeQuality:'high'});const scale=Math.min(1,420/Math.max(bitmap.width,bitmap.height)),canvas=document.createElement('canvas');canvas.width=Math.max(1,Math.round(bitmap.width*scale));canvas.height=Math.max(1,Math.round(bitmap.height*scale));canvas.getContext('2d').drawImage(bitmap,0,0,canvas.width,canvas.height);bitmap.close();const blob=await new Promise(resolve=>canvas.toBlob(resolve,'image/webp',.78));if(blob)await storeThumbnail(item,blob)}catch(error){bitmap?.close?.();console.warn('Thumbnail cache skipped',item.name,error)}}
function scheduleThumbnailCaching(items){const pending=items.filter(item=>item.type==='image'&&!item.thumbUrl);let index=0;const work=async deadline=>{while(index<pending.length&&(deadline?.timeRemaining?.()>5||!deadline)){await makeThumbnail(pending[index++]);if(!deadline)break}if(index<pending.length){if('requestIdleCallback' in window)requestIdleCallback(work,{timeout:1500});else setTimeout(()=>work(),120)}else trimPreviewCache().catch(console.warn)};if('requestIdleCallback' in window)requestIdleCallback(work,{timeout:1200});else setTimeout(()=>work(),120)}
async function trimPreviewCache(){const records=await readPreviewCache(),thumbs=records.filter(record=>record.kind==='thumbnail').sort((a,b)=>b.lastUsed-a.lastUsed),estimate=await navigator.storage?.estimate?.(),budget=Math.min(256*1024**2,Math.max(32*1024**2,(estimate?.quota||640*1024**2)*.08));let used=0,keep=0;for(const record of thumbs){const size=record.blob?.size||0;if(keep>=600||used+size>budget)break;used+=size;keep++}if(keep===thumbs.length)return;const db=await openHandleDb();await new Promise((resolve,reject)=>{const tx=db.transaction(CACHE_STORE,'readwrite'),store=tx.objectStore(CACHE_STORE);thumbs.slice(keep).forEach(record=>store.delete(record.id));tx.oncomplete=resolve;tx.onerror=()=>reject(tx.error)});db.close()}
async function clearPreviewCache(){const db=await openHandleDb();await new Promise((resolve,reject)=>{const tx=db.transaction(CACHE_STORE,'readwrite');tx.objectStore(CACHE_STORE).clear();tx.oncomplete=resolve;tx.onerror=()=>reject(tx.error)});db.close()}
const folderLoading = document.querySelector('#folderLoading');
const folderStatus = document.querySelector('#folderLoadingStatus');
const folderProgress = document.querySelector('#folderLoadingProgress');
const folderActions = document.querySelector('#folderLoadingActions');
let retryFolderLoad;
let folderBusy = false;

function showFolderProgress(loaded, total) {
  folderProgress.max = total;
  folderProgress.value = loaded;
  folderStatus.textContent = `${loaded.toLocaleString()} of ${total.toLocaleString()} files loaded · ${Math.floor(loaded / total * 100)}%`;
}

async function scanDirectory(handle, path, found) {
  for await (const [name, entry] of handle.entries()) {
    const entryPath = `${path}/${name}`;
    if (entry.kind === 'directory') await scanDirectory(entry, entryPath, found);
    else found.push({handle: entry, path: entryPath});
  }
}

async function runFolderLoad(getEntries, restore = false, remember) {
  if (folderBusy) return;
  folderBusy = true;
  retryFolderLoad = () => runFolderLoad(getEntries, restore, remember);
  folderActions.hidden = true;
  folderProgress.hidden = false;
  folderProgress.removeAttribute('value');
  folderStatus.textContent = 'Scanning folder…';
  if (!folderLoading.open) {
    const hasLibrary = images.length > 0;
    folderLoading.classList.toggle('folder-loading-pill', hasLibrary);
    if (hasLibrary) folderLoading.show();
    else folderLoading.showModal();
  }
  try {
    await yieldFolderPaint();
    await loadFiles(await getEntries(), restore);
    folderLoading.close();
    retryFolderLoad = null;
    remember?.().catch(console.warn);
    return true;
  } catch (error) {
    console.error(error);
    folderProgress.hidden = true;
    folderStatus.textContent = error.message === 'empty folder' ? 'This folder contains no files.' : 'Could not load this folder. Try again or choose another folder.';
    folderActions.hidden = false;
  } finally {
    folderBusy = false;
  }
}

function yieldFolderPaint() {
  return new Promise(resolve => requestAnimationFrame(() => setTimeout(resolve, 0)));
}


async function readLibrarySources() {
  const db = await openHandleDb();
  try {
    return await new Promise((resolve, reject) => {
      const request = db.transaction(HANDLE_STORE).objectStore(HANDLE_STORE).get(SOURCES_KEY);
      request.onsuccess = () => resolve(request.result);
      request.onerror = () => reject(request.error);
    });
  } finally { db.close(); }
}

async function persistLibrarySources() {
  const db = await openHandleDb();
  try {
    await new Promise((resolve, reject) => {
      const tx = db.transaction(HANDLE_STORE, 'readwrite');
      tx.objectStore(HANDLE_STORE).put(librarySources, SOURCES_KEY);
      tx.oncomplete = resolve;
      tx.onabort = () => reject(tx.error);
    });
  } finally { db.close(); }
}

async function addLibrarySource(source, restore = false) {
  let loaded = false;
  await runFolderLoad(async () => {
    if (!source.handle) return source.files;
    const found = [];
    await scanDirectory(source.handle, source.root, found);
    return found;
  }, restore, async () => {
    loaded = true;
    if (!librarySources.includes(source)) librarySources.push(source);
    const pending = pendingSources.indexOf(source);
    if (pending >= 0) pendingSources.splice(pending, 1);
    document.querySelector('#restoreFolder').hidden = pendingSources.length === 0;
    document.querySelector('#restoreMoreFolders').hidden = pendingSources.length === 0;
    await persistLibrarySources();
  });
  return loaded;
}

function availableRoot(name) {
  const used = new Set([...librarySources, ...pendingSources].map(source => source.root));
  let root = name;
  for (let suffix = 2; used.has(root); suffix++) root = `${name} (${suffix})`;
  return root;
}

folderLoading.addEventListener('cancel', event => {
  if (folderBusy) event.preventDefault();
});
document.querySelector('#retryFolder').addEventListener('click', () => retryFolderLoad?.());
document.querySelector('#selectAnotherFolder').addEventListener('click', () => {
  folderLoading.close();
  openFolder();
});
async function openFolder(){
  if(!window.showDirectoryPicker){folderInput.click();return}
  try {
    const handle = await window.showDirectoryPicker({mode:'read'});
    for (const source of [...librarySources, ...pendingSources]) {
      if (source.handle && await source.handle.isSameEntry(handle)) {
        await addLibrarySource(source);
        return;
      }
    }
    await addLibrarySource({handle, root: availableRoot(handle.name)});
  } catch(error) {
    if (error?.name !== 'AbortError') console.error(error);
  }
}
document.querySelector('#heroUpload').addEventListener('click', openFolder);
document.querySelector('#headerUpload').addEventListener('click', () => {
  document.querySelector('#librarySettings').close();
  openFolder();
});
folderInput.addEventListener('change', event => {
  const files = Array.from(event.target.files);
  event.target.value = '';
  if (!files.length) return;
  const name = files[0].webkitRelativePath.split('/')[0] || 'Selected files';
  const originalPaths = files.map(file => file.webkitRelativePath || file.name);
  const existing = librarySources.find(source => source.name === name && source.files?.length === files.length &&
    source.files.every((entry, index) => entry.originalPath === originalPaths[index] &&
      entry.file.size === files[index].size && entry.file.lastModified === files[index].lastModified));
  if (existing) return;
  const root = availableRoot(name);
  const entries = files.map((file, index) => ({
    file, originalPath: originalPaths[index],
    path: `${root}/${originalPaths[index].split('/').slice(1).join('/') || file.name}`,
  }));
  addLibrarySource({name, root, files: entries});
});
document.querySelector('#refreshButton').addEventListener('click',()=>location.reload());
document.querySelector('#hardRefreshButton').addEventListener('click',async()=>{await forgetFolderHandle().catch(console.error);localStorage.removeItem('lumaFolder');localStorage.removeItem('lumaView');localStorage.removeItem('lumaStructure');localStorage.removeItem('lumaGridSize');location.reload()});
async function reconnectFolder() {
  const source = pendingSources[0];
  if (!source || folderBusy) return;
  try {
    if (await source.handle.requestPermission({mode:'read'}) === 'granted') await addLibrarySource(source, true);
  } catch (error) { console.error(error); }
}
document.querySelector('#restoreFolder').addEventListener('click', reconnectFolder);
document.querySelector('#restoreMoreFolders').addEventListener('click', () => {
  document.querySelector('#librarySettings').close();
  reconnectFolder();
});
document.querySelector('#themeButton').addEventListener('click', event => {
  const dark = document.documentElement.classList.toggle('dark');
  event.currentTarget.setAttribute('aria-pressed', String(dark));
});
const installButton=document.querySelector('#installButton'),isIos=/iphone|ipad|ipod/i.test(navigator.userAgent);
if(isIos&&!window.matchMedia('(display-mode: standalone)').matches)installButton.hidden=false;
window.addEventListener('beforeinstallprompt',event=>{event.preventDefault();deferredInstallPrompt=event;installButton.hidden=false;installButton.classList.add('ready')});
window.addEventListener('appinstalled',()=>{deferredInstallPrompt=null;installButton.hidden=true});
installButton.addEventListener('click',async()=>{
  if(deferredInstallPrompt){const prompt=deferredInstallPrompt;deferredInstallPrompt=null;installButton.hidden=true;await prompt.prompt();await prompt.userChoice;return}
  const dialog=document.querySelector('#installDialog'),text=document.querySelector('#installInstructions');
  text.innerHTML=isIos?'<p>In Safari, tap <strong>Share</strong>, then choose <strong>Add to Home Screen</strong> and tap <strong>Add</strong>.</p>':'<p>Open the Chrome menu and choose <strong>Install app</strong> or <strong>Add to Home screen</strong>.</p>';dialog.showModal();
});
document.querySelector('#installClose').addEventListener('click',()=>document.querySelector('#installDialog').close());
document.querySelector('#clearCacheButton').addEventListener('click',()=>document.querySelector('#librarySettings').showModal());
if('serviceWorker' in navigator)window.addEventListener('load',()=>navigator.serviceWorker.register('./sw.js?v=66',{updateViaCache:'none'}).then(registration=>registration.update()).catch(console.error));
const appShell=document.querySelector('.app-shell');
const libraryToggle=document.querySelector('#libraryToggle');
libraryToggle.addEventListener('click',()=>{
  const collapsed=appShell.classList.toggle('library-collapsed');
  libraryToggle.setAttribute('aria-expanded',String(!collapsed));
  libraryToggle.setAttribute('aria-label',collapsed?'Open Library panel':'Close Library panel');
  libraryToggle.textContent='☰';
});

async function loadFiles(files,restore=false){
  if (!files.length) throw new Error('empty folder');
  showFolderProgress(0, files.length);
  const nextImages = [];
  const nextUrls = [];
  try {
    const batchSize = 32;
    for (let offset = 0; offset < files.length; offset += batchSize) {
      const batch = files.slice(offset, offset + batchSize);
      const loaded = await Promise.all(batch.map(async entry => ({
        entry,
        file: entry.handle ? await entry.handle.getFile() : entry.file || entry,
      })));
      for (const [position, {entry, file}] of loaded.entries()) {
        const index = offset + position;
        const path = entry.path || file.webkitRelativePath || file.name;
        const parts = path.split('/');
        const root=parts.length>1?parts[0]:'Selected files';
        const relativeFolder=parts.length>1?parts.slice(0,-1).join('/'):'';
        const folder=relativeFolder?relativeFolder.replaceAll('/',' / '):root;
        const url=URL.createObjectURL(file);nextUrls.push(url);
        const audioFile=file.type.startsWith('audio/')||/\.(mp3|m4a|aac|flac|wav|wave|ogg|oga|opus)$/i.test(file.name);
        const videoFile=file.type.startsWith('video/')||/\.(mp4|m4v|mov|webm|mkv|avi|wmv|mpeg|mpg|ogv)$/i.test(file.name);
        const type=(file.type==='application/pdf'||file.name.toLowerCase().endsWith('.pdf'))?'pdf':file.type.startsWith('image/')?'image':videoFile?'video':audioFile?'audio':'other';
        nextImages.push({file,url,index,name:file.name,path,folder,relativeFolder,root,size:file.size,type});
      }
      showFolderProgress(offset + loaded.length, files.length);
      await yieldFolderPaint();
    }
  } catch (error) {
    nextUrls.forEach(URL.revokeObjectURL);
    throw error;
  }
  const incoming = new Set(nextImages.map(item => item.path));
  const activePaths = new Set(audioLibrary.map(item => item.path));
  if (nextImages.some(item => activePaths.has(item.path))) stopMusic();
  for (const item of images) {
    if (!incoming.has(item.path)) continue;
    for (const url of [item.url, item.thumbUrl]) {
      if (url) URL.revokeObjectURL(url);
      urls.delete(url);
    }
  }
  nextUrls.forEach(url => urls.add(url));
  images = [...images.filter(item => !incoming.has(item.path)), ...nextImages];
  images.sort((a,b)=>a.path.localeCompare(b.path,undefined,{numeric:true,sensitivity:'base'}));
  emptyState.hidden=true;galleryView.hidden=false;buildFolders();
  const rememberedFolder=restore?localStorage.getItem('lumaFolder'):null,rememberedView=restore?localStorage.getItem('lumaView'):null,rememberedStructure=restore?localStorage.getItem('lumaStructure'):null;
  selectedFolder=rememberedFolder==='__all'||images.some(item=>item.folder===rememberedFolder)?rememberedFolder:'__all';setGridSize(gridSize);setViewMode(['image','folder','grid'].includes(rememberedView)?rememberedView:'grid',false);setStructureMode(rememberedStructure==='browse'?'browse':'flat',false);selectFolder(selectedFolder);saveFolderIndex(images).catch(console.warn);
  const library = images;
  yieldFolderPaint().then(async () => {
    if (images !== library) return;
    const pictures = library.filter(item => item.type === 'image');
    if (!pictures.length) return;
    await hydrateThumbnailCache(pictures, library).catch(error => console.warn('Preview cache could not be read', error));
    if (images === library) scheduleThumbnailCaching(pictures);
  });
}

function buildFolders(){
  const groups=new Map();images.forEach(img=>groups.set(img.folder,(groups.get(img.folder)||0)+1));
  document.querySelector('#folderCount').textContent=groups.size;
  document.querySelector('#allCount').textContent=images.length;
  folderList.replaceChildren(...[...groups.entries()].sort((a,b)=>a[0].localeCompare(b[0])).map(([name,count])=>{
    const button=document.createElement('button');button.className='nav-item';button.type='button';button.dataset.folder=name;
    button.innerHTML=`<span class="nav-icon">□</span><span title="${escapeHtml(name)}">${escapeHtml(name)}</span><span class="nav-count">${count}</span>`;
    return button;
  }));
}

document.querySelector('.sidebar').addEventListener('click',e=>{const button=e.target.closest('[data-folder]');if(button)selectFolder(button.dataset.folder)});
function selectFolder(folder){
  selectedFolder=folder;localStorage.setItem('lumaFolder',folder);document.querySelectorAll('[data-folder]').forEach(b=>b.classList.toggle('active',b.dataset.folder===folder));if(structureMode==='browse')browsePath=folder==='__all'?'':folder.replaceAll(' / ','/');
  document.querySelector('#galleryEyebrow').textContent=folder==='__all'?(images[0]?.root||'Library'):'Folder';
  document.querySelector('#searchInput').value='';configureTypeFilter();applyFilter();
}

document.querySelector('#searchInput').addEventListener('input',applyFilter);
function configureTypeFilter(){
  const scoped=images.filter(item=>structureMode==='browse'?(item.relativeFolder===browsePath||item.relativeFolder.startsWith(`${browsePath}/`)||!browsePath):(selectedFolder==='__all'||item.folder===selectedFolder)),types=[...new Set(scoped.map(item=>item.type))],filter=document.querySelector('#typeFilter');selectedTypes=new Set(types);filter.hidden=types.length<2;
  filter.querySelectorAll('[data-type-filter]').forEach(button=>{const available=types.includes(button.dataset.typeFilter);button.hidden=!available;button.classList.toggle('active',available);button.setAttribute('aria-pressed',String(available))});
}
document.querySelector('#typeFilter').addEventListener('click',event=>{const button=event.target.closest('[data-type-filter]');if(!button)return;const type=button.dataset.typeFilter;if(selectedTypes.has(type)){if(selectedTypes.size===1)return;selectedTypes.delete(type)}else selectedTypes.add(type);button.classList.toggle('active',selectedTypes.has(type));button.setAttribute('aria-pressed',String(selectedTypes.has(type)));applyFilter()});
function applyFilter(){
  durationObserver.disconnect();
  const sectionTitles = {image: 'Images', video: 'Videos', audio: 'Music', files: 'Files'};
  const folderTitle = structureMode === 'browse' ? browsePath.split('/').pop() : selectedFolder === '__all' ? '' : selectedFolder;
  document.querySelector('#galleryTitle').textContent = sectionTitles[librarySection] || folderTitle || 'All files';
  const q=document.querySelector('#searchInput').value.trim().toLowerCase();
  const inScope=img=>structureMode==='browse'?(q?(img.relativeFolder===browsePath||img.relativeFolder.startsWith(`${browsePath}/`)||!browsePath):img.relativeFolder===browsePath):(selectedFolder==='__all'||img.folder===selectedFolder);
  filtered=images.filter(img=>inScope(img)&&matchesLibrarySection(img)&&selectedTypes.has(img.type)&&(!q||img.name.toLowerCase().includes(q)||img.path.toLowerCase().includes(q)));
  const sort = document.querySelector('#librarySort').value;
  if (sort === 'name') filtered.sort((a, b) => a.name.localeCompare(b.name, undefined, {numeric: true}));
  if (sort === 'newest') filtered.sort((a, b) => b.file.lastModified - a.file.lastModified);
  if (sort === 'size') filtered.sort((a, b) => b.size - a.size);
  visible=filtered;rendered=0;imageViewIndex=0;galleryGrid.replaceChildren();document.querySelector('#galleryMeta').textContent=`${filtered.length.toLocaleString()} file${filtered.length===1?'':'s'}`;
  document.querySelector('#noResults').hidden=filtered.length!==0||structureMode==='browse'&&!q&&getChildFolders().length!==0;sentinel.hidden=true;
  if(structureMode==='browse'&&!q)renderFolderBrowser();else if(viewMode==='folder')renderFolderView();else if(viewMode==='image')renderImageView();else{sentinel.hidden=filtered.length===0;renderMore()}
  updateFileSelection();
}

function getChildFolders(){
  const prefix=browsePath?`${browsePath}/`:'';const children=new Map();
  images.forEach(item=>{if(!matchesLibrarySection(item)||!item.relativeFolder.startsWith(prefix)||item.relativeFolder===browsePath)return;const rest=item.relativeFolder.slice(prefix.length),name=rest.split('/')[0],path=prefix+name;children.set(path,(children.get(path)||0)+1)});
  return [...children.entries()].sort((a,b)=>a[0].localeCompare(b[0],undefined,{numeric:true,sensitivity:'base'}));
}
function renderFolderBrowser(){
  galleryGrid.className=`gallery-grid size-${gridSize} folder-browser`;const fragment=document.createDocumentFragment(),children=getChildFolders();document.querySelector('#galleryMeta').textContent=`${children.length} folder${children.length===1?'':'s'} · ${visible.length} file${visible.length===1?'':'s'}`;
  children.forEach(([path,count])=>{const button=document.createElement('button');button.className='folder-tile';button.type='button';button.dataset.openFolder=path;button.innerHTML=`<span class="folder-shape" aria-hidden="true"></span><strong>${escapeHtml(path.split('/').pop())}</strong><small>${count} file${count===1?'':'s'}</small>`;fragment.append(button)});
  visible.forEach((item,index)=>fragment.append(createTile(item,index)));galleryGrid.append(fragment);sentinel.hidden=true;updateFolderTrail();
}
function updateFolderTrail(){const trail=document.querySelector('#folderTrail');trail.hidden=structureMode!=='browse';document.querySelector('#folderUp').disabled=!browsePath;document.querySelector('#folderPath').textContent=browsePath?`${images[0]?.root||'Selected folder'} / ${browsePath}`:(images[0]?.root||'Selected folder')}

function renderMore(){
  if(viewMode!=='grid')return;
  if(rendered>=visible.length){sentinel.hidden=true;return}
  const fragment=document.createDocumentFragment();
  visible.slice(rendered,rendered+BATCH).forEach((img,i)=>{
    fragment.append(createTile(img,rendered+i));
  });
  rendered=Math.min(rendered+BATCH,visible.length);galleryGrid.append(fragment);sentinel.hidden=rendered>=visible.length;
  updateFileSelection();
}

function updateFileSelection() {
  const select = document.querySelector('#selectFiles');
  const share = document.querySelector('#shareFiles');
  select.textContent = selectingFiles ? 'Done selecting' : 'Select';
  select.setAttribute('aria-pressed', String(selectingFiles));
  share.hidden = !selectingFiles;
  share.disabled = selectedFiles.size === 0;
  share.textContent = selectedFiles.size ? `Share (${selectedFiles.size})` : 'Share';
  for (const button of galleryGrid.querySelectorAll('[data-index]')) {
    if (selectingFiles) button.setAttribute('aria-pressed', String(selectedFiles.has(visible[Number(button.dataset.index)]?.path)));
    else button.removeAttribute('aria-pressed');
  }
}

async function shareLocalFiles(items, status) {
  const files = items.map(item => item.file);
  try {
    if (!navigator.share || !navigator.canShare?.({files})) {
      status.textContent = 'This browser can’t share this selection. Try fewer files or another file type.';
      return;
    }
    await navigator.share({files});
    status.textContent = '';
  } catch (error) {
    if (error.name !== 'AbortError') status.textContent = 'Could not share these files.';
  }
}

const selectionStatus = document.querySelector('#fileSelectionStatus');
document.querySelector('#selectFiles').onclick = () => {
  selectingFiles = !selectingFiles;
  if (!selectingFiles) selectedFiles.clear();
  selectionStatus.textContent = selectingFiles ? 'Tap files to select them.' : '';
  updateFileSelection();
};
document.querySelector('#shareFiles').onclick = () => shareLocalFiles([...selectedFiles.values()], selectionStatus);
document.querySelector('#actionShareFile').onclick = () => shareLocalFiles([actionFile], document.querySelector('#fileActionStatus'));

const durationRows = new WeakMap();
const mediaDurations = new WeakMap();
let pendingDuration = Promise.resolve();
const durationObserver = new IntersectionObserver(entries => {
  for (const entry of entries) {
    if (!entry.isIntersecting) continue;
    const rowButton = entry.target;
    durationObserver.unobserve(rowButton);
    pendingDuration = pendingDuration.then(async () => {
      const {label, item} = durationRows.get(rowButton);
      if (!label.isConnected) return;
      const duration = await readMediaDuration(item);
      if (label.isConnected && duration) label.textContent = ` · ${duration}`;
    });
  }
});

function readMediaDuration(item) {
  if (!mediaDurations.has(item)) {
    mediaDurations.set(item, new Promise(resolve => {
      const media = document.createElement(item.type);
      const finish = duration => {
        clearTimeout(timer);
        media.onloadedmetadata = media.onerror = null;
        media.removeAttribute('src');
        media.load();
        resolve(Number.isFinite(duration) && duration > 0 ? formatTime(duration) : '');
      };
      const timer = setTimeout(() => finish(0), 2500);
      media.preload = 'metadata';
      media.onloadedmetadata = () => finish(media.duration);
      media.onerror = () => finish(0);
      media.src = item.url;
    }));
  }
  return mediaDurations.get(item);
}

function createTile(img,index){
  const button=document.createElement('button');button.className='tile';button.type='button';button.dataset.index=index;button.setAttribute('aria-label',`Open ${img.name}`);
  if(img.type==='pdf'){button.classList.add('pdf-tile');const preview=document.createElement('span');preview.className='pdf-preview';preview.innerHTML='<b>PDF</b><span>Document</span>';button.append(preview)}else if(img.type==='image'){const pic=document.createElement('img');pic.src=img.thumbUrl||img.url;pic.alt=img.name;pic.loading='lazy';pic.decoding='async';button.append(pic)}else if(img.type==='audio'){button.classList.add('audio-tile');const preview=document.createElement('span');preview.className='audio-preview';preview.innerHTML=`<b>♪</b><span>${escapeHtml(getFileExtension(img.name))} audio</span>`;button.append(preview)}else{button.classList.add('file-tile');const preview=document.createElement('span');preview.className='file-preview';const badge=document.createElement('b');badge.textContent=getFileExtension(img.name);const kind=document.createElement('span');kind.textContent=getFileKind(img.file);preview.append(badge,kind);button.append(preview)}
  const info=document.createElement('span');info.className='tile-info';info.textContent=img.name;const details=document.createElement('small');details.textContent=`${img.folder} · ${getFileExtension(img.name)} · ${formatBytes(img.size)}`;info.append(details);button.append(info);
  const isList = gridSize === 'list' && viewMode === 'grid';
  if (!isList && !(librarySection === 'audio' && img.type === 'audio')) return button;
  if (isList && (img.type === 'audio' || img.type === 'video')) {
    const duration = document.createElement('span');
    details.append(duration);
    durationRows.set(button, {label: duration, item: img});
    durationObserver.observe(button);
  }
  const row = document.createElement('div');
  row.className = isList ? 'list-file-row' : 'music-card-row';
  row.append(button, createFileActionsButton(img));
  return row;
}

function createFileActionsButton(img) {
  const actions = document.createElement('button');
  actions.type = 'button';
  actions.className = 'icon-button file-row-actions';
  actions.textContent = '⋮';
  actions.setAttribute('aria-label', `Actions for ${img.name}`);
  actions.setAttribute('aria-haspopup', 'dialog');
  actions.addEventListener('click', () => showFileActions(img));
  return actions;
}

const fileActions = document.querySelector('#fileActions');
let actionFile;
function showFileActions(item) {
  actionFile = item;
  document.querySelector('#actionPlayNow').hidden = item.type !== 'audio';
  document.querySelector('#actionPlayNext').hidden = item.type !== 'audio' || item === currentTrack;
  document.querySelector('#actionFileName').textContent = item.name;
  document.querySelector('#actionFileDetails').textContent = `${item.path} · ${getFileExtension(item.name)} · ${formatBytes(item.size)}`;
  document.querySelector('#fileActionStatus').textContent = '';
  fileActions.showModal();
}
document.querySelector('#actionOpenFile').onclick = () => {
  const index = visible.indexOf(actionFile);
  fileActions.close();
  if (index >= 0) openLightbox(index);
};
function playFromLibrary(item, next) {
  fileActions.close();
  if (!currentTrack) {
    prepareAudioQueue(item);
    loadAudio(item);
    return;
  }
  if (item === currentTrack) {
    audioElement.play().catch(updateAudioPlayButton);
    return;
  }
  if (!audioItemByPath(item.path)) audioLibrary.push(item);
  if (next) {
    audioHistory = audioHistory.filter(path => path !== item.path);
    audioQueue = [item.path, ...audioQueue.filter(path => path !== item.path)];
    renderAudioQueue();
  } else {
    playAudioPath(item.path);
  }
}
document.querySelector('#actionPlayNow').onclick = () => playFromLibrary(actionFile, false);
document.querySelector('#actionPlayNext').onclick = () => playFromLibrary(actionFile, true);
document.querySelector('#actionCopyPath').onclick = async () => {
  const status = document.querySelector('#fileActionStatus');
  try {
    await navigator.clipboard.writeText(actionFile.path);
    status.textContent = 'Relative path copied.';
  } catch { status.textContent = 'Could not copy the path.'; }
};

function renderFolderView(){
  galleryGrid.className='folder-view';
  const groups=new Map();visible.forEach((img,index)=>{if(!groups.has(img.folder))groups.set(img.folder,[]);groups.get(img.folder).push({img,index})});
  const fragment=document.createDocumentFragment();
  groups.forEach((items,name)=>{
    const section=document.createElement('section');section.className='folder-section';
    const heading=document.createElement('div');heading.className='folder-section-head';heading.innerHTML=`<h2>${escapeHtml(name)}</h2><span>${items.length} file${items.length===1?'':'s'}</span>`;
    const grid=document.createElement('div');grid.className='gallery-grid size-medium';items.forEach(({img,index})=>grid.append(createTile(img,index)));
    section.append(heading,grid);fragment.append(section);
  });galleryGrid.append(fragment);
}

function renderImageView(){
  galleryGrid.className='image-view';if(!visible.length)return;
  imageViewIndex=Math.max(0,Math.min(imageViewIndex,visible.length-1));const img=visible[imageViewIndex];
  const media=img.type==='pdf'?`<span class="pdf-inline-preview"><b>PDF</b><span>${escapeHtml(img.name)}</span><small>Open document</small></span>`:img.type==='image'?`<img src="${img.url}" alt="${escapeHtml(img.name)}">`:img.type==='audio'?`<span class="audio-inline-preview"><b>♪</b><span>${escapeHtml(img.name)}</span><small>${escapeHtml(getFileExtension(img.name))} audio · ${formatBytes(img.size)}</small></span>`:`<span class="file-inline-preview"><b>${escapeHtml(getFileExtension(img.name))}</b><span>${escapeHtml(img.name)}</span><small>${escapeHtml(getFileKind(img.file))} · ${formatBytes(img.size)}</small></span>`;
  galleryGrid.innerHTML=`<div class="image-stage"><button type="button" class="image-step" data-step="-1" aria-label="Previous file">‹</button><button type="button" class="image-focus" data-index="${imageViewIndex}" aria-label="Open ${escapeHtml(img.name)} fullscreen">${media}</button><button type="button" class="image-step" data-step="1" aria-label="Next file">›</button></div><div class="image-details"><strong>${escapeHtml(img.name)}</strong><span>${escapeHtml(img.folder)} · ${imageViewIndex+1} of ${visible.length}</span></div>`;
  if (librarySection === 'audio' && img.type === 'audio') {
    galleryGrid.querySelector('.image-details').append(createFileActionsButton(img));
  }
  updateFileSelection();
}

function setViewMode(mode,rerender=true){
  viewMode=mode;localStorage.setItem('lumaView',mode);galleryView.classList.toggle('mode-image',mode==='image');document.querySelectorAll('[data-view]').forEach(button=>button.classList.toggle('active',button.dataset.view===mode));if(mode==='grid')galleryGrid.className=`gallery-grid size-${gridSize}`;
  document.querySelector('.segmented').hidden=mode!=='grid';if(rerender)applyFilter();
}
function setGridSize(size){gridSize=size;localStorage.setItem('lumaGridSize',size);document.querySelectorAll('[data-size]').forEach(button=>button.classList.toggle('active',button.dataset.size===size));if(viewMode==='grid')galleryGrid.className=`gallery-grid size-${size}${structureMode==='browse'?' folder-browser':''}`}
function setStructureMode(mode,rerender=true){
  structureMode=mode;localStorage.setItem('lumaStructure',mode);document.querySelectorAll('[data-structure]').forEach(button=>button.classList.toggle('active',button.dataset.structure===mode));document.querySelector('.view-switch').hidden=mode==='browse';document.querySelector('.segmented').hidden=mode==='browse'||viewMode!=='grid';document.querySelector('#folderTrail').hidden=mode!=='browse';if(mode==='browse'){viewMode='grid';browsePath='';selectedFolder='__all';document.querySelectorAll('[data-folder]').forEach(button=>button.classList.toggle('active',button.dataset.folder==='__all'))}else{document.querySelector('#galleryEyebrow').textContent=selectedFolder==='__all'?(images[0]?.root||'Library'):'Folder'}if(rerender){configureTypeFilter();applyFilter()}
}
new IntersectionObserver(entries=>{if(entries[0].isIntersecting)renderMore()},{rootMargin:'800px'}).observe(sentinel);
galleryGrid.addEventListener('click',e=>{
  const fileButton = e.target.closest('[data-index]');
  if (selectingFiles && fileButton) {
    const item = visible[Number(fileButton.dataset.index)];
    if (!item) return;
    if (selectedFiles.has(item.path)) selectedFiles.delete(item.path);
    else selectedFiles.set(item.path, item);
    selectionStatus.textContent = `${selectedFiles.size} selected`;
    updateFileSelection();
    return;
  }
  const folder=e.target.closest('[data-open-folder]');if(folder){browsePath=folder.dataset.openFolder;document.querySelector('#searchInput').value='';configureTypeFilter();applyFilter();return}
  const step=e.target.closest('[data-step]');if(step){imageViewIndex=(imageViewIndex+Number(step.dataset.step)+visible.length)%visible.length;galleryGrid.replaceChildren();renderImageView();return}
  const tile=e.target.closest('[data-index]');if(tile)openLightbox(Number(tile.dataset.index));
});

function openLightbox(index){currentIndex=index;lightbox.showModal();document.body.style.overflow='hidden';updateLightbox()}
async function updateLightbox(item=visible[currentIndex]){
  if(!item)return;const image=document.querySelector('#lightboxImage'),fileViewer=document.querySelector('#fileViewer');
  lightbox.classList.toggle('viewing-pdf',item.type==='pdf');
  lightbox.classList.toggle('viewing-audio',item.type==='audio');
  hideMediaName();
  cancelPdfRenders();if(pdfDocument){pdfDocument.destroy();pdfDocument=null}
  if(item.type!=='audio'){audioPlayer.hidden=true}
  const video=document.querySelector('#localVideo');
  video.hidden=item.type!=='video';
  document.querySelector('#videoPlayer').hidden = video.hidden;
  lightbox.classList.toggle('viewing-video', !video.hidden);
  lightbox.classList.toggle('viewing-image', item.type === 'image');
  document.querySelector('#videoControls').hidden = video.hidden;
  if(video.hidden && videoDock.hidden){video.pause();video.removeAttribute('src')}
  if (!videoDock.hidden && item.type !== 'video') video.hidden = false;
  if(item.type==='video'){image.hidden=true;pdfViewer.hidden=true;fileViewer.hidden=true;openLocalVideo(item)}
  else if(item.type==='pdf'){image.hidden=true;image.removeAttribute('src');fileViewer.hidden=true;pdfViewer.hidden=false;await loadPdf(item)}else if(item.type==='image'){pdfViewer.hidden=true;fileViewer.hidden=true;image.hidden=false;image.src=item.url;image.alt=item.name}else if(item.type==='audio'){pdfViewer.hidden=true;fileViewer.hidden=true;image.hidden=true;image.removeAttribute('src');audioPlayer.hidden=false;if(currentTrack!==item){prepareAudioQueue(item);loadAudio(item)}}else{pdfViewer.hidden=true;image.hidden=true;image.removeAttribute('src');fileViewer.hidden=false;document.querySelector('#fileViewerIcon').textContent=getFileExtension(item.name);document.querySelector('#fileViewerName').textContent=item.name;document.querySelector('#fileViewerMeta').textContent=`${getFileKind(item.file)} · ${formatBytes(item.size)}`;const open=document.querySelector('#fileOpen'),download=document.querySelector('#fileDownload');open.href=item.url;download.href=item.url;download.download=item.name}
  document.querySelector('#lightboxName').textContent=item.name;document.querySelector('#lightboxPath').textContent=item.path;document.querySelector('#lightboxCaption').textContent=`${currentIndex+1} of ${visible.length}`;
}
function showMediaName(){const item=visible[currentIndex],overlay=document.querySelector('#mediaNameOverlay');if(!item)return;clearTimeout(mediaNameTimer);overlay.textContent=item.name;overlay.classList.add('visible');mediaNameTimer=setTimeout(hideMediaName,2800)}
function hideMediaName(){clearTimeout(mediaNameTimer);document.querySelector('#mediaNameOverlay').classList.remove('visible')}
document.querySelector('#lightboxImage').addEventListener('click',showMediaName);
const photoSurface = document.querySelector('#lightboxImage');
let photoTouch;
photoSurface.addEventListener('touchstart', event => {
  photoTouch = event.touches.length === 1 ? event.touches[0] : null;
}, {passive: true});
photoSurface.addEventListener('touchcancel', () => { photoTouch = null; }, {passive: true});
photoSurface.addEventListener('touchend', event => {
  const start = photoTouch;
  photoTouch = null;
  if (!start || event.touches.length) return;
  const end = [...event.changedTouches].find(touch => touch.identifier === start.identifier);
  if (!end) return;
  const dx = end.clientX - start.clientX;
  const dy = end.clientY - start.clientY;
  if (Math.abs(dx) < 48 || Math.abs(dx) < Math.abs(dy) * 1.5) return;
  event.preventDefault();
  const step = dx < 0 ? 1 : -1;
  for (let offset = 1; offset < visible.length; offset++) {
    const index = (currentIndex + step * offset + visible.length) % visible.length;
    if (visible[index].type !== 'image') continue;
    currentIndex = index;
    updateLightbox();
    break;
  }
}, {passive: false});
document.querySelector('#pdfCanvasWrap').addEventListener('click',event=>{if(!event.target.closest('button,input,a')){showMediaName();showPdfPageIndicator()}});

function audioTrackTitle(name){return name.replace(/\.[^.]+$/,'').replaceAll(/[_-]+/g,' ').trim()||name}
function audioPaths(){return audioLibrary.map(item=>item.path)}
function shuffled(items){const result=[...items];for(let index=result.length-1;index>0;index--){const swap=Math.floor(Math.random()*(index+1));[result[index],result[swap]]=[result[swap],result[index]]}return result}
function prepareAudioQueue(item){audioLibrary=visible.filter(entry=>entry.type==='audio');const paths=audioPaths(),current=item.path,position=paths.indexOf(current),ordered=position<0?paths:[...paths.slice(position+1),...paths.slice(0,position)];audioHistory=[];audioQueue=audioOrder==='shuffle'?shuffled(ordered):ordered}
function audioItemByPath(path){return audioLibrary.find(item=>item.type==='audio'&&item.path===path)}
function audioQueueRow(item,role){
  const row=document.createElement('div');row.className=`audio-queue-row ${role}`;row.dataset.queuePath=item.path;
  const copy=document.createElement('div');copy.className='audio-queue-copy';const title=document.createElement('strong');title.textContent=audioTrackTitle(item.name);const meta=document.createElement('span');meta.textContent=role==='current'?'Playing now':`${getFileExtension(item.name)} · ${item.folder}`;copy.append(title,meta);
  const menu=document.createElement('details');menu.className='audio-queue-menu';const summary=document.createElement('summary');summary.setAttribute('aria-label',`Options for ${item.name}`);summary.textContent='⋮';const options=document.createElement('div');
  if(role!=='current'){for(const [action,label] of [['play-now','Play now'],['play-next','Play next'],['remove','Remove from list']]){const button=document.createElement('button');button.type='button';button.dataset.queueAction=action;button.textContent=label;options.append(button)}}else{const restart=document.createElement('button');restart.type='button';restart.dataset.queueAction='restart';restart.textContent='Restart song';options.append(restart)}
  menu.append(summary,options);row.append(copy,menu);return row;
}
function renderAudioQueue(){
  const contents=document.querySelector('#audioQueueContents');if(!contents)return;contents.replaceChildren();const current=currentTrack;
  if(current){const section=document.createElement('div');section.className='audio-queue-section';section.id='queueCurrent';const heading=document.createElement('p');heading.textContent='Now playing';section.append(heading,audioQueueRow(current,'current'));contents.append(section)}
  const played=audioHistory.map(audioItemByPath).filter(Boolean).reverse();if(played.length){const section=document.createElement('div');section.className='audio-queue-section';const heading=document.createElement('p');heading.textContent='Previously played';section.append(heading,...played.map(item=>audioQueueRow(item,'played')));contents.prepend(section)}
  const upcoming=audioQueue.map(audioItemByPath).filter(Boolean),section=document.createElement('div'),heading=document.createElement('p');section.className='audio-queue-section';heading.textContent='Up next';section.append(heading);if(upcoming.length)section.append(...upcoming.map(item=>audioQueueRow(item,'upcoming')));else{const empty=document.createElement('span');empty.className='audio-queue-empty';empty.textContent='Nothing else is queued';section.append(empty)}contents.append(section);document.querySelector('#audioQueueCount').textContent=String(upcoming.length);
  scrollQueueToCurrent();
}
function playAudioPath(path,{remember=true}={}) {
  const track = audioItemByPath(path);
  if (!track) return;
  if (remember && currentTrack && currentTrack !== track) {
    audioHistory = audioHistory.filter(entry => entry !== currentTrack.path);
    audioHistory.push(currentTrack.path);
  }
  audioHistory = audioHistory.filter(entry => entry !== path);
  audioQueue = audioQueue.filter(entry => entry !== path);
  loadAudio(track);
}
function loadAudio(item){
  currentTrack = item;
  updateMiniPlayer();
  document.querySelector('#audioTitle').textContent=audioTrackTitle(item.name);document.querySelector('#audioMeta').textContent=`${getFileExtension(item.name)} · ${formatBytes(item.size)} · ${item.folder}`;document.querySelector('#audioError').hidden=true;document.querySelector('#audioSeek').value=0;document.querySelector('#audioElapsed').textContent='0:00';document.querySelector('#audioDuration').textContent='0:00';
  if(audioElement.src!==item.url){audioElement.src=item.url;audioElement.load()}audioElement.playbackRate=Number(document.querySelector('#audioSpeed').value);audioElement.volume=Number(document.querySelector('#audioVolume').value);audioElement.play().catch(()=>{document.querySelector('#audioError').hidden=false;updateAudioPlayButton()});
  if('mediaSession' in navigator&&'MediaMetadata' in window){navigator.mediaSession.metadata=new MediaMetadata({title:audioTrackTitle(item.name),artist:item.folder||'Luma',album:item.root||'Local files'});navigator.mediaSession.playbackState='playing'}
  renderAudioQueue();
}
function formatTime(seconds){if(!Number.isFinite(seconds)||seconds<0)return '0:00';const whole=Math.floor(seconds),hours=Math.floor(whole/3600),minutes=Math.floor(whole%3600/60),secs=String(whole%60).padStart(2,'0');return hours?`${hours}:${String(minutes).padStart(2,'0')}:${secs}`:`${minutes}:${secs}`}
function updateAudioPlayButton(){const button=document.querySelector('#audioPlay'),playing=!audioElement.paused&&!audioElement.ended;button.textContent=playing?'❚❚':'▶';button.setAttribute('aria-label',playing?'Pause':'Play');audioPlayer.classList.toggle('audio-element-playing',playing);if('mediaSession' in navigator)navigator.mediaSession.playbackState=playing?'playing':'paused'}
function moveAudio(direction){
  const current=currentTrack;if(direction<0){const previous=audioHistory.pop();if(!previous){audioElement.currentTime=0;return}if(current?.type==='audio')audioQueue.unshift(current.path);playAudioPath(previous,{remember:false});return}
  if (!audioQueue.length && audioRepeatMode === 'all' && current) {
    const completed = [...audioHistory, current.path];
    audioQueue = audioOrder === 'shuffle' ? shuffled(completed) : completed;
    if (audioQueue[0] === current.path && audioQueue.length > 1) audioQueue.push(audioQueue.shift());
    if (audioQueue.length === 1) audioElement.currentTime = 0;
  }
  const next=audioQueue[0];if(!next){if(audioElement.ended)stopMusic();else audioElement.pause();return}playAudioPath(next);
}
document.querySelector('#audioPlay').addEventListener('click',()=>{if(audioElement.paused)audioElement.play().catch(()=>document.querySelector('#audioError').hidden=false);else audioElement.pause()});
document.querySelector('#audioPrevious').addEventListener('click',()=>{if(audioElement.currentTime>3)audioElement.currentTime=0;else moveAudio(-1)});document.querySelector('#audioNext').addEventListener('click',()=>moveAudio(1));
function scrollQueueToCurrent() {
  const contents = document.querySelector('#audioQueueContents');
  const current = document.querySelector('#queueCurrent');
  if (current) contents.scrollTop = current.offsetTop;
}
function toggleAudioQueue(open) {
  const queue = document.querySelector('#audioQueue');
  queue.hidden = !open;
  audioPlayer.classList.toggle('queue-open', open);
  if (open) audioPlayer.querySelector('.audio-details').open = false;
  document.querySelector('#audioQueueToggle').setAttribute('aria-expanded', String(open));
  if (open) scrollQueueToCurrent();
}
document.querySelector('#audioQueueToggle').addEventListener('click', () => toggleAudioQueue(document.querySelector('#audioQueue').hidden));
document.querySelector('#audioQueueClose').addEventListener('click', () => {
  toggleAudioQueue(false);
  document.querySelector('#audioQueueToggle').focus();
});
document.querySelector('#audioShuffleButton').addEventListener('click', event => {
  audioOrder = audioOrder === 'shuffle' ? 'ordered' : 'shuffle';
  const enabled = audioOrder === 'shuffle';
  event.currentTarget.setAttribute('aria-pressed', String(enabled));
  const remaining = audioPaths().filter(path => audioQueue.includes(path));
  audioQueue = enabled ? shuffled(remaining) : remaining;
  renderAudioQueue();
});
document.querySelector('#audioSettingsToggle').addEventListener('click', event => {
  const settings = document.querySelector('#audioSettings');
  settings.hidden = !settings.hidden;
  event.currentTarget.setAttribute('aria-expanded', String(!settings.hidden));
});
document.querySelector('#audioQueue').addEventListener('click',event=>{const action=event.target.closest('[data-queue-action]');if(!action)return;const path=action.closest('[data-queue-path]')?.dataset.queuePath;if(!path)return;if(action.dataset.queueAction==='play-now')playAudioPath(path);else if(action.dataset.queueAction==='play-next'){audioHistory=audioHistory.filter(entry=>entry!==path);audioQueue=audioQueue.filter(entry=>entry!==path);audioQueue.unshift(path);renderAudioQueue()}else if(action.dataset.queueAction==='remove'){audioHistory=audioHistory.filter(entry=>entry!==path);audioQueue=audioQueue.filter(entry=>entry!==path);renderAudioQueue()}else if(action.dataset.queueAction==='restart'){audioElement.currentTime=0;audioElement.play()}document.querySelectorAll('.audio-queue-menu[open]').forEach(menu=>menu.removeAttribute('open'))});
document.querySelector('#audioRepeat').addEventListener('click', event => {
  audioRepeatMode = {off: 'all', all: 'one', one: 'off'}[audioRepeatMode];
  const button = event.currentTarget;
  button.setAttribute('aria-pressed', String(audioRepeatMode !== 'off'));
  button.title = {off: 'Repeat off', all: 'Repeat queue', one: 'Repeat track'}[audioRepeatMode];
  button.setAttribute('aria-label', button.title);
  button.querySelector('small').hidden = audioRepeatMode !== 'one';
});
document.querySelector('#audioSeek').addEventListener('input',event=>{if(Number.isFinite(audioElement.duration))audioElement.currentTime=Number(event.currentTarget.value)/100*audioElement.duration});document.querySelector('#audioVolume').addEventListener('input',event=>audioElement.volume=Number(event.currentTarget.value));document.querySelector('#audioSpeed').addEventListener('change',event=>audioElement.playbackRate=Number(event.currentTarget.value));
audioElement.addEventListener('play',updateAudioPlayButton);audioElement.addEventListener('pause',updateAudioPlayButton);audioElement.addEventListener('loadedmetadata',()=>{document.querySelector('#audioDuration').textContent=formatTime(audioElement.duration)});audioElement.addEventListener('timeupdate',()=>{document.querySelector('#audioElapsed').textContent=formatTime(audioElement.currentTime);document.querySelector('#audioSeek').value=audioElement.duration?audioElement.currentTime/audioElement.duration*100:0;if('mediaSession' in navigator&&Number.isFinite(audioElement.duration)&&audioElement.duration>0)try{navigator.mediaSession.setPositionState({duration:audioElement.duration,playbackRate:audioElement.playbackRate,position:Math.min(audioElement.currentTime,audioElement.duration)})}catch{}});audioElement.addEventListener('error',()=>{document.querySelector('#audioError').hidden=false;updateAudioPlayButton()});audioElement.addEventListener('ended',()=>{if(audioRepeatMode==='one'){audioElement.currentTime=0;audioElement.play()}else moveAudio(1)});
if('mediaSession' in navigator){[['play',()=>audioElement.play()],['pause',()=>audioElement.pause()],['previoustrack',()=>moveAudio(-1)],['nexttrack',()=>moveAudio(1)],['seekbackward',details=>audioElement.currentTime=Math.max(0,audioElement.currentTime-(details.seekOffset||10))],['seekforward',details=>audioElement.currentTime=Math.min(audioElement.duration||0,audioElement.currentTime+(details.seekOffset||10))],['seekto',details=>{if(details.seekTime!=null)audioElement.currentTime=details.seekTime}]].forEach(([action,handler])=>{try{navigator.mediaSession.setActionHandler(action,handler)}catch{}})}

async function getPdfJs(){
  if(!pdfjsPromise)pdfjsPromise=Promise.resolve().then(()=>{const lib=window.pdfjsLib;if(!lib)throw new Error('PDF.js failed to load');lib.GlobalWorkerOptions.workerSrc=new URL('./vendor/pdf.worker.min.js',location.href).href;return lib});
  return pdfjsPromise;
}
async function loadPdf(item){
  const loading=document.querySelector('#pdfLoading');loading.textContent='Rendering PDF…';loading.hidden=false;pdfPageNumber=1;pdfFitMode=document.querySelector('#fitPdfOnOpen').checked;pdfScale=Number(document.querySelector('#defaultPdfZoom').value)/100;document.querySelector('#pdfDocName').textContent=item.name;
  try{const lib=await getPdfJs(),bytes=new Uint8Array(await item.file.arrayBuffer());pdfDocument=await lib.getDocument({data:bytes}).promise;document.querySelector('#pdfPageCount').textContent=`/ ${pdfDocument.numPages}`;await renderPdfPages()}catch(error){loading.textContent='This PDF could not be rendered. Try selecting the folder again.';console.error(error)}
}
function cancelPdfRenders(){pdfRenderGeneration++;pdfRenderTasks.forEach(task=>task.cancel());pdfRenderTasks.clear()}
async function renderPdfPages(){
  if(!pdfDocument)return;const loading=document.querySelector('#pdfLoading'),wrap=document.querySelector('#pdfCanvasWrap'),generation=++pdfRenderGeneration,currentPage=pdfPageNumber;loading.hidden=false;loading.textContent='Rendering PDF…';pdfRenderTasks.forEach(task=>task.cancel());pdfRenderTasks.clear();pdfPages.replaceChildren();
  try{
    const firstPage=await pdfDocument.getPage(1),firstBase=firstPage.getViewport({scale:1}),wrapStyle=getComputedStyle(wrap),horizontalPadding=(parseFloat(wrapStyle.paddingLeft)||0)+(parseFloat(wrapStyle.paddingRight)||0),availableWidth=Math.max(1,wrap.clientWidth-horizontalPadding);if(pdfFitMode)pdfScale=availableWidth/firstBase.width;pdfScale=Math.max(.25,Math.min(4,pdfScale));const frameWidth=firstBase.width*pdfScale;
    for(let pageNumber=1;pageNumber<=pdfDocument.numPages;pageNumber++){
      if(generation!==pdfRenderGeneration)return;const page=pageNumber===1?firstPage:await pdfDocument.getPage(pageNumber),base=page.getViewport({scale:1}),pageScale=frameWidth/base.width,viewport=page.getViewport({scale:pageScale}),pixelRatio=Math.min(window.devicePixelRatio||1,2),section=document.createElement('section'),canvas=document.createElement('canvas'),context=canvas.getContext('2d');
      section.className='pdf-page';section.dataset.page=pageNumber;section.setAttribute('aria-label',`PDF page ${pageNumber}`);section.style.width=`${viewport.width}px`;section.style.height=`${viewport.height}px`;canvas.width=Math.floor(viewport.width*pixelRatio);canvas.height=Math.floor(viewport.height*pixelRatio);canvas.style.width=`${viewport.width}px`;canvas.style.height=`${viewport.height}px`;section.append(canvas);pdfPages.append(section);
      const task=page.render({canvasContext:context,viewport,transform:pixelRatio===1?null:[pixelRatio,0,0,pixelRatio,0,0]});pdfRenderTasks.add(task);try{await task.promise}catch(error){if(error?.name!=='RenderingCancelledException')throw error}finally{pdfRenderTasks.delete(task)}if(pageNumber===1)loading.hidden=true;
    }
    updatePdfPageUi();if(currentPage>1)scrollToPdfPage(currentPage,false);loading.hidden=true;
  }catch(error){if(error?.name!=='RenderingCancelledException')console.error(error)}
}
function hidePdfPageIndicator(){clearTimeout(pdfPageIndicatorTimer);document.querySelector('#pdfPageIndicator').classList.remove('visible')}
function showPdfPageIndicator(){const indicator=document.querySelector('#pdfPageIndicator');clearTimeout(pdfPageIndicatorTimer);indicator.classList.add('visible');pdfPageIndicatorTimer=setTimeout(hidePdfPageIndicator,1800)}
function updatePdfPageUi(){document.querySelector('#pdfPage').textContent=pdfPageNumber;document.querySelector('#pdfZoomInput').value=Math.round(pdfScale*100);showPdfPageIndicator()}
function scrollToPdfPage(pageNumber,smooth=true){const wrap=document.querySelector('#pdfCanvasWrap'),page=pdfPages.querySelector(`[data-page="${pageNumber}"]`);if(!page)return;pdfPageNumber=pageNumber;updatePdfPageUi();wrap.scrollTo({top:page.offsetTop-pdfPages.offsetTop-16,behavior:smooth?'smooth':'auto'})}
document.querySelector('#pdfZoomOut').addEventListener('click',()=>{pdfFitMode=false;pdfScale-=.2;renderPdfPages()});document.querySelector('#pdfZoomIn').addEventListener('click',()=>{pdfFitMode=false;pdfScale+=.2;renderPdfPages()});
function applyPdfZoomInput(){const input=document.querySelector('#pdfZoomInput'),value=Number(input.value);if(!Number.isFinite(value)){input.value=Math.round(pdfScale*100);return}pdfFitMode=false;pdfScale=Math.max(25,Math.min(400,value))/100;input.value=Math.round(pdfScale*100);renderPdfPages()}
document.querySelector('#pdfZoomInput').addEventListener('change',applyPdfZoomInput);document.querySelector('#pdfZoomInput').addEventListener('keydown',event=>{if(event.key==='Enter'){event.preventDefault();event.currentTarget.blur()}});
document.querySelector('#pdfFit').addEventListener('click',()=>{pdfFitMode=true;renderPdfPages()});
document.querySelector('#pdfFullscreen').addEventListener('click',async()=>{try{if(pdfViewer.requestFullscreen)await pdfViewer.requestFullscreen({navigationUI:'hide'});else await pdfViewer.webkitRequestFullscreen?.()}catch(error){console.error(error)}});
function hidePdfFullscreenExit(){clearTimeout(pdfFullscreenTimer);document.querySelector('#pdfFullscreenExit').classList.remove('visible')}
document.querySelector('#pdfFullscreenHotspot').addEventListener('click',()=>{const button=document.querySelector('#pdfFullscreenExit');clearTimeout(pdfFullscreenTimer);button.classList.add('visible');pdfFullscreenTimer=setTimeout(hidePdfFullscreenExit,2600)});
document.querySelector('#pdfFullscreenExit').addEventListener('click',event=>{event.stopPropagation();hidePdfFullscreenExit();if(document.fullscreenElement)document.exitFullscreen();else document.webkitExitFullscreen?.()});
function hidePdfFileNav(){clearTimeout(pdfFileNavTimer);document.querySelectorAll('.pdf-file-nav').forEach(button=>button.classList.remove('visible'))}
function showPdfFileNav(direction){hidePdfFileNav();document.querySelector(`#pdfFile${direction<0?'Prev':'Next'}`).classList.add('visible');pdfFileNavTimer=setTimeout(hidePdfFileNav,2600)}
document.querySelector('#pdfFilePrevHotspot').addEventListener('click',()=>showPdfFileNav(-1));document.querySelector('#pdfFileNextHotspot').addEventListener('click',()=>showPdfFileNav(1));
async function moveFromPdfFullscreen(direction){hidePdfFileNav();const targetIndex=(currentIndex+direction+visible.length)%visible.length,target=visible[targetIndex],fullscreen=document.fullscreenElement||document.webkitFullscreenElement;if(target?.type!=='pdf'&&fullscreen){if(document.fullscreenElement)await document.exitFullscreen();else await document.webkitExitFullscreen?.()}currentIndex=targetIndex;updateLightbox()}
document.querySelector('#pdfFilePrev').addEventListener('click',event=>{event.stopPropagation();moveFromPdfFullscreen(-1)});document.querySelector('#pdfFileNext').addEventListener('click',event=>{event.stopPropagation();moveFromPdfFullscreen(1)});
function handlePdfFullscreenChange(){hidePdfFullscreenExit();hidePdfFileNav();if(pdfDocument&&pdfFitMode)setTimeout(renderPdfPages,50)}
document.addEventListener('fullscreenchange',handlePdfFullscreenChange);document.addEventListener('webkitfullscreenchange',handlePdfFullscreenChange);
document.querySelector('#pdfDownload').addEventListener('click',()=>{const item=visible[currentIndex];if(item?.type!=='pdf')return;const link=document.createElement('a');link.href=item.url;link.download=item.name;link.click()});
let pdfScrollFrame=0;document.querySelector('#pdfCanvasWrap').addEventListener('scroll',event=>{showPdfPageIndicator();cancelAnimationFrame(pdfScrollFrame);pdfScrollFrame=requestAnimationFrame(()=>{if(!pdfDocument)return;const wrap=event.currentTarget,center=wrap.scrollTop+wrap.clientHeight/2;let closest=pdfPageNumber,distance=Infinity;pdfPages.querySelectorAll('.pdf-page').forEach(page=>{const pageCenter=page.offsetTop-pdfPages.offsetTop+page.offsetHeight/2,gap=Math.abs(pageCenter-center);if(gap<distance){distance=gap;closest=Number(page.dataset.page)}});if(closest!==pdfPageNumber){pdfPageNumber=closest;updatePdfPageUi()}})});
window.addEventListener('resize',()=>{if(lightbox.open&&pdfDocument&&pdfFitMode)renderPdfPages()});
function move(direction){currentIndex=(currentIndex+direction+visible.length)%visible.length;updateLightbox()}
document.querySelector('#prevButton').addEventListener('click',()=>move(-1));document.querySelector('#nextButton').addEventListener('click',()=>move(1));
document.querySelector('#closeLightbox').addEventListener('click',()=>lightbox.close());lightbox.addEventListener('close',()=>{hideMediaName();hidePdfPageIndicator();document.body.style.overflow='';cancelPdfRenders();if(pdfDocument){pdfDocument.destroy();pdfDocument=null}});
document.addEventListener('keydown', event => {
  if (!lightbox.open || event.target.closest('input, select, textarea')) return;
  const direction = event.key === 'ArrowLeft' ? -1 : event.key === 'ArrowRight' ? 1 : 0;
  if (!direction) return;
  if (lightbox.classList.contains('viewing-video')) {
    if (videoControlsLocked) return;
    event.preventDefault();
    skipVideo(direction * videoSkipInterval());
  } else move(direction);
});
document.querySelector('.segmented').addEventListener('click', event => {
  const button = event.target.closest('[data-size]');
  if (!button) return;
  const listChanged = (gridSize === 'list') !== (button.dataset.size === 'list');
  setGridSize(button.dataset.size);
  if (listChanged) applyFilter();
});
document.querySelector('.view-switch').addEventListener('click',e=>{const button=e.target.closest('[data-view]');if(button)setViewMode(button.dataset.view)});
document.querySelector('#structureSwitch').addEventListener('click',e=>{const button=e.target.closest('[data-structure]');if(button)setStructureMode(button.dataset.structure)});
document.querySelector('#folderUp').addEventListener('click',()=>{if(!browsePath)return;browsePath=browsePath.split('/').slice(0,-1).join('/');document.querySelector('#searchInput').value='';configureTypeFilter();applyFilter()});
window.addEventListener('beforeunload',()=>urls.forEach(URL.revokeObjectURL));
function escapeHtml(value){const div=document.createElement('div');div.textContent=value;return div.innerHTML}
function getFileExtension(name){const parts=name.split('.');return parts.length>1?parts.pop().slice(0,8).toUpperCase():'FILE'}
function getFileKind(file){if(file.type)return file.type.split('/').pop().replaceAll(/[-_+]/g,' ');return 'Unknown file type'}
function formatBytes(bytes){if(!Number.isFinite(bytes)||bytes<1)return '0 B';const units=['B','KB','MB','GB','TB'],power=Math.min(Math.floor(Math.log(bytes)/Math.log(1024)),units.length-1);return `${(bytes/1024**power).toFixed(power?1:0)} ${units[power]}`}

async function restoreSavedFolder(){
  const saved = await readLibrarySources().catch(() => null);
  if (saved) librarySources.push(...saved);
  else {
    const handle = await getFolderHandle().catch(() => null);
    const files = await getFolderFiles().catch(() => null);
    if (handle) librarySources.push({handle, root: handle.name});
    else if (files?.length) librarySources.push({files, root: files[0].path.split('/')[0]});
  }
  const refresh = await takeRefreshSnapshot().catch(() => null);
  if (refresh) {
    for (const source of librarySources) {
      if (source.handle && await source.handle.queryPermission({mode:'read'}).catch(() => 'prompt') !== 'granted') {
        pendingSources.push(source);
      }
    }
    document.querySelector('#restoreMoreFolders').hidden = !pendingSources.length;
    if (await runFolderLoad(() => refresh.files, true)) {
      [...libraryNavigation.querySelectorAll('[data-section]')].find(button => button.dataset.section === refresh.section)?.click();
      browsePath = refresh.browsePath;
      searchField.value = refresh.search;
      applyFilter();
    }
    return;
  }
  for (const source of librarySources) {
    if (source.handle) {
      const permission = await source.handle.queryPermission({mode:'read'}).catch(() => 'prompt');
      if (permission !== 'granted') {
        pendingSources.push(source);
        continue;
      }
    }
    if (!(await addLibrarySource(source, true))) break;
  }
  document.querySelector('#restoreFolder').hidden = pendingSources.length === 0;
  document.querySelector('#restoreMoreFolders').hidden = pendingSources.length === 0;
}
const sectionSearch = new Map();
const searchField = document.querySelector('#searchInput');
const librarySort = document.querySelector('#librarySort');
librarySort.value = localStorage.getItem('lumaSort:all') || 'path';
librarySort.addEventListener('change', () => {
  localStorage.setItem(`lumaSort:${librarySection}`, librarySort.value);
  applyFilter();
});
for (const id of ['fitPdfOnOpen', 'containImages']) {
  const option = document.getElementById(id);
  const saved = localStorage.getItem(id);
  if (saved !== null) option.checked = saved === 'true';
  option.addEventListener('change', () => {
    localStorage.setItem(id, String(option.checked));
    if (id === 'containImages') document.body.classList.toggle('contain-images', option.checked);
  });
}
document.body.classList.toggle('contain-images', document.querySelector('#containImages').checked);
const libraryNavigation = document.querySelector('.media-nav');

function matchesLibrarySection(item) {
  if (librarySection === 'all') return true;
  if (librarySection === 'files') return item.type === 'pdf' || item.type === 'other';
  return item.type === librarySection;
}

libraryNavigation.addEventListener('click', event => {
  const button = event.target.closest('[data-section]');
  if (!button || button.dataset.section === librarySection) return;
  sectionSearch.set(librarySection, searchField.value);
  librarySection = button.dataset.section;
  librarySort.value = localStorage.getItem(`lumaSort:${librarySection}`) || 'path';
  searchField.value = sectionSearch.get(librarySection) || '';
  libraryNavigation.querySelector('[aria-current]')?.removeAttribute('aria-current');
  button.setAttribute('aria-current', 'page');
  setGridSize(localStorage.getItem(`lumaLayout:${librarySection}`) || 'medium');
  configureTypeFilter();
  applyFilter();
});
document.querySelector('.segmented').addEventListener('click', event => {
  const option = event.target.closest('[data-size]');
  if (option) localStorage.setItem(`lumaLayout:${librarySection}`, option.dataset.size);
});
document.querySelector('#viewOptionsButton').addEventListener('click', () => document.querySelector('#viewOptions').showModal());
document.querySelector('#clearPreviewCacheAction').addEventListener('click', async event => {
  const button = event.currentTarget;
  const status = document.querySelector('#cacheStatus');
  button.disabled = true;
  try {
    await clearPreviewCache();
    status.textContent = 'Preview cache cleared.';
  } catch {
    status.textContent = 'Could not clear the preview cache.';
  } finally {
    button.disabled = false;
  }
});
lightbox.addEventListener('close', () => {
  if (lightbox.classList.contains('viewing-video')) showVideoMiniPlayer();
});
const miniPlayer = document.querySelector('#miniPlayer');
const miniPause = document.querySelector('#miniPause');

function updateMiniPlayer() {
  const playing = currentTrack && !audioElement.paused && !audioElement.ended;
  miniPlayer.hidden = !currentTrack || lightbox.open;
  document.body.classList.toggle('has-mini-player', !miniPlayer.hidden);
  document.querySelector('#miniTitle').textContent = currentTrack ? audioTrackTitle(currentTrack.name) : '';
  document.querySelector('#miniFolder').textContent = currentTrack?.folder || '';
  miniPause.textContent = playing ? 'Ⅱ' : '▶';
  miniPause.setAttribute('aria-label', playing ? 'Pause' : 'Play');
  const progress = audioElement.currentTime / audioElement.duration;
  document.querySelector('#miniProgress').value = Number.isFinite(progress) ? progress : 0;
}

function stopMusic() {
  currentTrack = null;
  audioQueue = [];
  audioHistory = [];
  audioLibrary = [];
  audioElement.pause();
  audioElement.removeAttribute('src');
  audioElement.load();
  updateMiniPlayer();
}

document.querySelector('#miniOpen').addEventListener('click', () => {
  if (!currentTrack) return;
  lightbox.showModal();
  document.body.style.overflow = 'hidden';
  updateLightbox(currentTrack);
  updateMiniPlayer();
});
miniPause.addEventListener('click', () => document.querySelector('#audioPlay').click());
document.querySelector('#miniNext').addEventListener('click', () => moveAudio(1));
document.querySelector('#miniStop').addEventListener('click', stopMusic);
for (const event of ['play', 'pause', 'timeupdate', 'loadedmetadata', 'ended']) {
  audioElement.addEventListener(event, updateMiniPlayer);
}
lightbox.addEventListener('close', updateMiniPlayer);
const audioDial = document.querySelector('#audioDial');
const dialTime = document.querySelector('#dialTime');
const dialSpeed = document.querySelector('#dialSpeed');
let dialGesture = null;

function dialAngle(event) {
  const box = audioDial.getBoundingClientRect();
  return Math.atan2(event.clientY - box.top - box.height / 2, event.clientX - box.left - box.width / 2);
}

function endDialGesture() {
  if (!dialGesture) return;
  clearTimeout(dialGesture.timer);
  if (!dialSpeed.hidden) audioElement.playbackRate = dialGesture.speed;
  dialSpeed.hidden = true;
  dialGesture = null;
}

audioDial.addEventListener('pointerdown', event => {
  if (dialGesture || event.button !== 0 || !Number.isFinite(audioElement.duration)) return;
  audioDial.querySelector('input').focus({preventScroll: true});
  audioDial.setPointerCapture(event.pointerId);
  const draggingDot = Boolean(event.target.closest('.audio-dial-orbit span'));
  dialGesture = {
    id: event.pointerId, x: event.clientX, y: event.clientY,
    angle: dialAngle(event), position: audioElement.currentTime,
    speed: audioElement.playbackRate, dragging: draggingDot,
    timer: draggingDot ? null : setTimeout(() => {
      if (audioElement.paused) return;
      audioElement.playbackRate = 2;
      dialSpeed.hidden = false;
    }, 450),
  };
});
audioDial.addEventListener('pointermove', event => {
  const gesture = dialGesture;
  if (gesture?.id !== event.pointerId || !dialSpeed.hidden) return;
  if (!gesture.dragging && Math.hypot(event.clientX - gesture.x, event.clientY - gesture.y) < 8) return;
  gesture.dragging = true;
  clearTimeout(gesture.timer);
  const angle = dialAngle(event);
  const turn = Math.atan2(Math.sin(angle - gesture.angle), Math.cos(angle - gesture.angle));
  gesture.angle = angle;
  gesture.position = Math.max(0, Math.min(audioElement.duration, gesture.position + turn / (2 * Math.PI) * audioElement.duration));
  audioElement.currentTime = gesture.position;
});
for (const event of ['pointerup', 'pointercancel', 'lostpointercapture']) {
  audioDial.addEventListener(event, pointer => {
    if (pointer.pointerId === dialGesture?.id) endDialGesture();
  });
}
lightbox.addEventListener('close', endDialGesture);
audioElement.addEventListener('emptied', endDialGesture);
for (const event of ['timeupdate', 'loadedmetadata', 'emptied']) {
  audioElement.addEventListener(event, () => {
    dialTime.textContent = formatTime(audioElement.currentTime);
    const progress = audioElement.currentTime / audioElement.duration;
    audioDial.style.setProperty('--dial-angle', `${Number.isFinite(progress) ? Math.min(1, Math.max(0, progress)) * 360 : 0}deg`);
    document.querySelector('#audioSeek').setAttribute('aria-valuetext', `${dialTime.textContent} of ${formatTime(audioElement.duration)}`);
  });
}
const localVideo = document.querySelector('#localVideo');
let videoSwipeStart;
function canSwipeVideo() {
  return lightbox.open && lightbox.classList.contains('viewing-video') &&
    !document.fullscreenElement && !localVideo.webkitDisplayingFullscreen &&
    localVideo.parentElement.id === 'videoPlayer';
}
localVideo.addEventListener('touchstart', event => {
  videoSwipeStart = canSwipeVideo() && event.touches.length === 1 ? event.touches[0] : null;
}, {passive: true});
localVideo.addEventListener('touchcancel', () => { videoSwipeStart = null; }, {passive: true});
localVideo.addEventListener('touchend', event => {
  const start = videoSwipeStart;
  videoSwipeStart = null;
  if (!start || event.touches.length || !canSwipeVideo()) return;
  const end = Array.from(event.changedTouches).find(touch => touch.identifier === start.identifier);
  if (!end) return;
  const dx = end.clientX - start.clientX;
  const dy = end.clientY - start.clientY;
  if (Math.abs(dx) < 48 || Math.abs(dx) < Math.abs(dy) * 1.5) return;
  event.preventDefault();
  moveBetweenVideos(dx < 0 ? 1 : -1);
}, {passive: false});

function moveBetweenVideos(direction) {
  const startIndex = visible.indexOf(activeVideo);
  if (startIndex < 0) return;
  for (let offset = 1; offset < visible.length; offset++) {
    const index = (startIndex + direction * offset + visible.length) % visible.length;
    if (visible[index].type !== 'video') continue;
    const playing = !localVideo.paused && !localVideo.ended;
    currentIndex = index;
    updateLightbox();
    if (playing) localVideo.play().catch(() => {});
    break;
  }
}
const videoControls = document.querySelector('#videoControls');
const videoTopControls = document.querySelector('#videoTopControls');
const videoDock = document.querySelector('#videoDock');
const videoSpeed = document.querySelector('#videoSpeed');
const videoPlay = document.querySelector('#videoPlay');
const videoSeek = document.querySelector('#videoSeek');
const videoStatus = document.querySelector('#videoStatus');
const defaultVideoSpeed = document.querySelector('#defaultVideoSpeed');
const rememberVideo = document.querySelector('#rememberVideo');
let activeVideo;
let captionUrl;
let lastSavedSecond = -1;

function bindViewerSetting(id, apply = () => {}) {
  const field = document.getElementById(id);
  const key = `lumaSetting:${id}`;
  const saved = localStorage.getItem(key);
  const isCheckbox = field.type === 'checkbox';
  if (saved !== null) {
    if (isCheckbox) field.checked = saved === 'true';
    else field.value = saved;
  }
  function sync() {
    const value = isCheckbox ? field.checked : field.value;
    apply(value);
    return value;
  }
  sync();
  field.addEventListener('change', () => localStorage.setItem(key, String(sync())));
}
bindViewerSetting('softImageBackdrop', value => document.body.classList.toggle('soft-image-backdrop', value));
bindViewerSetting('defaultPdfZoom');
bindViewerSetting('autoNextVideo');
const videoSkipSetting = document.querySelector('#videoSkipSeconds');
function videoSkipInterval() {
  return Math.min(3600, Math.max(1, Math.round(Number(videoSkipSetting.value) || 10)));
}
bindViewerSetting('videoSkipSeconds', () => {
  videoSkipSetting.value = videoSkipInterval();
});
bindViewerSetting('defaultMusicSpeed', value => {
  document.querySelector('#audioSpeed').value = value;
  if (dialSpeed.hidden) audioElement.playbackRate = Number(value);
});
bindViewerSetting('defaultMusicVolume', value => {
  document.querySelector('#defaultMusicVolumeLabel').textContent = `${value}%`;
  document.querySelector('#audioVolume').value = Number(value) / 100;
  audioElement.volume = Number(value) / 100;
});
const fitPdfOption = document.querySelector('#fitPdfOnOpen');
const syncPdfZoom = () => { document.querySelector('#defaultPdfZoom').disabled = fitPdfOption.checked; };
fitPdfOption.addEventListener('change', syncPdfZoom);
syncPdfZoom();

defaultVideoSpeed.value = localStorage.getItem('lumaVideoSpeed') || '1';
rememberVideo.checked = localStorage.getItem('lumaVideoResume') !== 'false';
defaultVideoSpeed.onchange = () => localStorage.setItem('lumaVideoSpeed', defaultVideoSpeed.value);
rememberVideo.onchange = () => localStorage.setItem('lumaVideoResume', String(rememberVideo.checked));

function videoResumeKey() {
  return `lumaVideo:${activeVideo.path}:${activeVideo.size}:${activeVideo.file.lastModified}`;
}

function clearVideoCaptions() {
  localVideo.querySelector('track')?.remove();
  if (captionUrl) URL.revokeObjectURL(captionUrl);
  captionUrl = undefined;
}

function openLocalVideo(item) {
  moveVideo(document.querySelector('#videoPlayer'), videoControls);
  setVideoDockVisible(false);
  localVideo.controls = false;
  document.querySelector('#videoTitle').textContent = item.name;
  if (activeVideo === item && localVideo.getAttribute('src')) return;
  activeVideo = item;
  lastSavedSecond = -1;
  clearVideoCaptions();
  videoStatus.textContent = '';
  videoSeek.value = 0;
  document.querySelector('#videoTime').textContent = '0:00';
  localVideo.controls = false;
  localVideo.src = item.url;
  videoSpeed.value = defaultVideoSpeed.value || '1';
  localVideo.playbackRate = Number(videoSpeed.value);
}

localVideo.addEventListener('loadedmetadata', () => {
  document.querySelector('#videoTime').textContent = `${formatTime(localVideo.currentTime)} / ${formatTime(localVideo.duration)}`;
  if (!activeVideo || !rememberVideo.checked) return;
  const time = Number(localStorage.getItem(videoResumeKey()));
  if (time > 0 && time < localVideo.duration - 2) localVideo.currentTime = time;
});
localVideo.addEventListener('timeupdate', () => {
  if (!Number.isFinite(localVideo.duration) || !localVideo.duration) return;
  videoSeek.value = localVideo.currentTime / localVideo.duration * 1000;
  document.querySelector('#videoTime').textContent = `${formatTime(localVideo.currentTime)} / ${formatTime(localVideo.duration)}`;
  const second = Math.floor(localVideo.currentTime);
  if (activeVideo && rememberVideo.checked && second !== lastSavedSecond) {
    lastSavedSecond = second;
    try { localStorage.setItem(videoResumeKey(), String(second)); } catch {}
  }
});
localVideo.addEventListener('error', () => { videoStatus.textContent = 'Your browser could not play this video format.'; });
for (const event of ['play', 'pause', 'ended']) {
  localVideo.addEventListener(event, () => {
    const playing = !localVideo.paused && !localVideo.ended;
    videoPlay.textContent = playing ? 'Pause' : 'Play';
    videoPlay.dataset.playing = String(playing);
    const center = document.querySelector('#videoCenterPlay');
    center.textContent = playing ? 'Ⅱ' : '▶';
    center.setAttribute('aria-label', playing ? 'Pause video' : 'Play video');
  });
}
localVideo.addEventListener('ended', () => {
  if (!activeVideo) return;
  localStorage.removeItem(videoResumeKey());
  if (!document.querySelector('#autoNextVideo').checked) return;
  const index = visible.indexOf(activeVideo);
  const next = visible.findIndex((item, position) => position > index && item.type === 'video');
  if (!lightbox.open || !lightbox.classList.contains('viewing-video') || index < 0 || next < 0) return;
  currentIndex = next;
  updateLightbox();
  localVideo.play().catch(() => {});
});
videoPlay.onclick = () => {
  if (localVideo.paused) localVideo.play().catch(() => { videoStatus.textContent = 'Video could not start.'; });
  else localVideo.pause();
};
videoSeek.oninput = () => {
  if (Number.isFinite(localVideo.duration)) localVideo.currentTime = Number(videoSeek.value) / 1000 * localVideo.duration;
};
function skipVideo(seconds) {
  if (Number.isFinite(localVideo.duration)) {
    localVideo.currentTime = Math.max(0, Math.min(localVideo.duration, localVideo.currentTime + seconds));
  }
}
localVideo.addEventListener('click', event => {
  if (localVideo.controls) return;
  if (document.fullscreenElement === videoPlayer) {
    if (videoControlsLocked) { showVideoUnlock(); return; }
    const box = localVideo.getBoundingClientRect();
    const direction = event.clientX - box.left < box.width / 2 ? -1 : 1;
    if (videoTapTimer && direction === videoTapDirection) {
      clearTimeout(videoTapTimer);
      videoTapTimer = null;
      skipVideo(direction * videoSkipInterval());
      return;
    }
    clearTimeout(videoTapTimer);
    videoTapDirection = direction;
    videoTapTimer = setTimeout(() => {
      videoTapTimer = null;
      if (videoPlayer.classList.contains('video-controls-hidden')) revealVideoControls();
      else hideVideoControls();
    }, 280);
  }
  else videoPlay.click();
});
document.querySelector('#videoPrevious').onclick = () => moveBetweenVideos(-1);
document.querySelector('#videoNext').onclick = () => moveBetweenVideos(1);
document.querySelector('#videoCenterPlay').onclick = () => { if (!videoControlsLocked) videoPlay.click(); };
document.querySelector('#videoMute').onclick = () => { localVideo.muted = !localVideo.muted; };
localVideo.addEventListener('volumechange', () => {
  const button = document.querySelector('#videoMute');
  button.title = localVideo.muted ? 'Unmute' : 'Mute';
  button.setAttribute('aria-label', button.title);
  button.setAttribute('aria-pressed', String(localVideo.muted));
});
videoSpeed.onchange = () => { localVideo.playbackRate = Number(videoSpeed.value); };
const videoPlayer = document.querySelector('#videoPlayer');
let fullscreenControlsTimer;
let videoTapTimer, videoTapDirection, videoUnlockTimer;
let videoControlsLocked = false;
const videoUnlock = document.querySelector('#videoUnlock');
function showVideoUnlock() {
  clearTimeout(videoUnlockTimer);
  videoUnlock.hidden = false;
  videoUnlockTimer = setTimeout(() => { videoUnlock.hidden = true; }, 2000);
}
const videoMore = document.querySelector('#videoMore');
videoMore.onclick = () => {
  const open = videoPlayer.classList.toggle('video-more-open');
  videoMore.setAttribute('aria-expanded', String(open));
  revealVideoControls();
};

function hideVideoControls() {
  clearTimeout(fullscreenControlsTimer);
  videoPlayer.classList.remove('video-more-open');
  videoMore.setAttribute('aria-expanded', 'false');
  videoPlayer.classList.add('video-controls-hidden');
  videoControls.inert = true;
  videoTopControls.inert = true;
}

function revealVideoControls() {
  if (document.fullscreenElement !== videoPlayer || videoControlsLocked) return;
  videoPlayer.classList.remove('video-controls-hidden');
  videoControls.inert = false;
  videoTopControls.inert = false;
  clearTimeout(fullscreenControlsTimer);
  fullscreenControlsTimer = setTimeout(() => {
    if (videoPlayer.classList.contains('video-more-open')) return;
    if ((videoControls.contains(document.activeElement) || videoTopControls.contains(document.activeElement)) &&
        document.activeElement.matches(':focus-visible')) return;
    hideVideoControls();
  }, 2000);
}
for (const event of ['input', 'change', 'focusout']) {
  videoPlayer.addEventListener(event, revealVideoControls);
}
videoPlayer.addEventListener('pointermove', event => {
  if (event.pointerType === 'mouse' && (event.movementX || event.movementY)) revealVideoControls();
});
document.querySelector('#videoLock').onclick = () => {
  videoControlsLocked = true;
  clearTimeout(videoTapTimer);
  videoTapTimer = null;
  videoPlayer.classList.add('video-locked');
  showVideoUnlock();
  hideVideoControls();
};
videoUnlock.onclick = () => {
  videoControlsLocked = false;
  videoPlayer.classList.remove('video-locked');
  clearTimeout(videoUnlockTimer);
  videoUnlock.hidden = true;
  revealVideoControls();
};
document.addEventListener('keydown', revealVideoControls);

document.querySelector('#videoFullscreen').onclick = async () => {
  try {
    const player = document.querySelector('#videoPlayer');
    if (document.fullscreenElement === player) await document.exitFullscreen();
    else if (player.requestFullscreen) await player.requestFullscreen();
    else if (localVideo.webkitEnterFullscreen) localVideo.webkitEnterFullscreen();
    else throw new Error();
  } catch { videoStatus.textContent = 'Fullscreen is unavailable on this device.'; }
};
document.addEventListener('fullscreenchange', () => {
  clearTimeout(videoTapTimer);
  clearTimeout(videoUnlockTimer);
  videoTapTimer = null;
  videoPlayer.classList.remove('video-locked');
  videoControlsLocked = false;
  videoUnlock.hidden = true;
  videoPlayer.classList.remove('video-more-open');
  videoMore.setAttribute('aria-expanded', 'false');
  clearTimeout(fullscreenControlsTimer);
  videoPlayer.classList.remove('video-controls-hidden');
  videoControls.inert = false;
  const fullscreenButton = document.querySelector('#videoFullscreen');
  fullscreenButton.title = document.fullscreenElement === videoPlayer ? 'Exit fullscreen' : 'Enter fullscreen';
  fullscreenButton.setAttribute('aria-label', fullscreenButton.title);
  revealVideoControls();
});
const videoOrientation = document.querySelector('#videoOrientation');
const videoCaptions = document.querySelector('#videoCaptions');
let lockedOrientation;
function nextVideoOrientation() {
  const landscape = lockedOrientation ? lockedOrientation === 'landscape' : matchMedia('(orientation: landscape)').matches;
  return landscape ? 'portrait' : 'landscape';
}
function updateOrientationLabel() {
  const label = 'Switch to ' + nextVideoOrientation();
  videoOrientation.title = label;
  videoOrientation.setAttribute('aria-label', label);
}
videoOrientation.onclick = async () => {
  const target = nextVideoOrientation();
  revealVideoControls();
  try {
    if (!screen.orientation?.lock) throw new Error();
    await screen.orientation.lock(target);
    if (document.fullscreenElement !== videoPlayer) return;
    lockedOrientation = target;
    updateOrientationLabel();
    videoStatus.textContent = '';
  } catch {
    videoStatus.textContent = 'Orientation lock is unavailable here. Try rotating your device.';
    revealVideoControls();
  }
};
document.addEventListener('fullscreenchange', () => {
  const fullscreen = document.fullscreenElement === videoPlayer;
  videoTopControls.hidden = !fullscreen;
  videoTopControls.inert = false;
  if (fullscreen) {
    videoTopControls.prepend(videoCaptions);
    updateOrientationLabel();
  } else {
    document.querySelector('#videoExtras').insertBefore(videoCaptions, document.querySelector('#videoPopup'));
    if (lockedOrientation) screen.orientation?.unlock?.();
    lockedOrientation = undefined;
  }
});
screen.orientation?.addEventListener?.('change', updateOrientationLabel);
videoCaptions.onclick = () => {
  revealVideoControls();
  document.querySelector('#videoCaptionFile').click();
};
document.querySelector('#videoCaptionFile').onchange = event => {
  const file = event.target.files[0];
  event.target.value = '';
  if (!file) return;
  clearVideoCaptions();
  captionUrl = URL.createObjectURL(file);
  const track = document.createElement('track');
  track.kind = 'subtitles';
  track.label = file.name;
  track.src = captionUrl;
  track.default = true;
  localVideo.append(track);
  track.track.mode = 'showing';
};
document.body.append(videoDock);
const miniVideoPreview = document.querySelector('#miniVideoPreview');
const miniVideoPlay = document.querySelector('#miniVideoPlay');

function moveVideo(parent, before = null) {
  if (localVideo.parentNode === parent) return;
  if (parent.moveBefore && localVideo.isConnected) {
    parent.moveBefore(localVideo, before);
  } else {
    const wasPlaying = !localVideo.paused && !localVideo.ended;
    parent.insertBefore(localVideo, before);
    if (wasPlaying) localVideo.play().catch(() => {});
  }
}

function setVideoDockVisible(visible) {
  videoDock.hidden = !visible;
  document.body.classList.toggle('has-video-mini', visible);
}

function showVideoMiniPlayer() {
  if (!activeVideo || !localVideo.getAttribute('src') || document.pictureInPictureElement === localVideo ||
      localVideo.webkitPresentationMode === 'picture-in-picture') return;
  document.querySelector('#miniVideoTitle').textContent = activeVideo.name;
  localVideo.hidden = false;
  localVideo.controls = false;
  moveVideo(miniVideoPreview);
  setVideoDockVisible(true);
  syncVideoMiniPlayer();
}

function syncVideoMiniPlayer() {
  const playing = !localVideo.paused && !localVideo.ended;
  miniVideoPlay.textContent = playing ? 'Ⅱ' : '▶';
  miniVideoPlay.setAttribute('aria-label', playing ? 'Pause video' : 'Play video');
  const progress = localVideo.currentTime / localVideo.duration;
  document.querySelector('#miniVideoProgress').value = Number.isFinite(progress) ? progress : 0;
}

for (const event of ['play', 'pause', 'ended', 'timeupdate', 'loadedmetadata']) {
  localVideo.addEventListener(event, syncVideoMiniPlayer);
}
miniVideoPlay.onclick = () => videoPlay.click();
miniVideoPreview.onclick = () => document.querySelector('#videoExpand').click();
for (const event of ['leavepictureinpicture', 'webkitpresentationmodechanged']) {
  localVideo.addEventListener(event, () => { if (!lightbox.open) showVideoMiniPlayer(); });
}
document.querySelector('#videoPopup').onclick = async () => {
  try {
    if (document.pictureInPictureEnabled && localVideo.requestPictureInPicture) {
      await localVideo.requestPictureInPicture();
      lightbox.close();
      return;
    }
    if (localVideo.webkitSupportsPresentationMode?.('picture-in-picture')) {
      localVideo.webkitSetPresentationMode('picture-in-picture');
      lightbox.close();
      return;
    }
  } catch {}
  showVideoMiniPlayer();
  lightbox.close();
};
document.querySelector('#videoExpand').onclick = () => {
  if (!activeVideo || lightbox.open) return;
  lightbox.showModal();
  document.body.style.overflow = 'hidden';
  updateLightbox(activeVideo);
  localVideo.controls = false;
};
document.querySelector('#videoStop').onclick = () => {
  localVideo.pause();
  setVideoDockVisible(false);
  moveVideo(document.querySelector('#videoPlayer'), videoControls);
  localVideo.controls = false;
};

const offlineStatus = document.querySelector('#offlineStatus');
offlineStatus.textContent = 'Offline availability has not been verified.';
if ('caches' in window) {
  caches.keys().then(keys => {
    if (keys.some(key => /^luma-v\d+$/.test(key))) offlineStatus.textContent = 'App files are cached for offline use.';
  }).catch(() => {});
}
document.querySelector('#resetPreferences').onclick = () => {
  if (!confirm('Restore default viewer, player, and library preferences?')) return;
  const preferences = new Set(['lumaFolder', 'lumaView', 'lumaStructure', 'lumaGridSize',
    'lumaVideoSpeed', 'lumaVideoResume', 'fitPdfOnOpen', 'containImages']);
  for (const key of Object.keys(localStorage)) {
    if (preferences.has(key) || /^luma(?:Sort|Layout|Setting):/.test(key)) localStorage.removeItem(key);
  }
  location.reload();
};
async function takeRefreshSnapshot() {
  const token = sessionStorage.getItem(REFRESH_KEY);
  if (!token) return null;
  sessionStorage.removeItem(REFRESH_KEY);
  const db = await openHandleDb();
  try {
    return await new Promise((resolve, reject) => {
      const tx = db.transaction(HANDLE_STORE, 'readwrite');
      const store = tx.objectStore(HANDLE_STORE);
      const request = store.get(REFRESH_KEY);
      let snapshot = null;
      request.onsuccess = () => {
        if (request.result?.token !== token) return;
        snapshot = request.result;
        store.delete(REFRESH_KEY);
      };
      tx.oncomplete = () => resolve(snapshot);
      tx.onabort = () => reject(tx.error);
    });
  } finally { db.close(); }
}

document.querySelector('#mobileRefresh').onclick = async event => {
  if (folderBusy) return;
  if (!images.length) { location.reload(); return; }
  const button = event.currentTarget;
  const status = document.querySelector('#mobileRefreshStatus');
  button.disabled = true;
  status.textContent = 'Keeping your open folders…';
  try {
    const token = crypto.randomUUID();
    const snapshot = {
      token,
      files: images.map(({file, path}) => ({file, path})),
      section: librarySection,
      search: searchField.value,
      browsePath,
    };
    const db = await openHandleDb();
    try {
      await new Promise((resolve, reject) => {
        const tx = db.transaction(HANDLE_STORE, 'readwrite');
        tx.objectStore(HANDLE_STORE).put(snapshot, REFRESH_KEY);
        tx.oncomplete = resolve;
        tx.onabort = () => reject(tx.error);
      });
    } finally { db.close(); }
    sessionStorage.setItem(REFRESH_KEY, token);
    location.reload();
  } catch {
    status.textContent = 'Could not keep the open folders for a reload. Your library is still open.';
    button.disabled = false;
  }
};
restoreSavedFolder();
