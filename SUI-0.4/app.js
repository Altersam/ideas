/* SUI 0.4.1: overlapping semantic spaces, exact Venn membership, background navigation. */
(() => {
"use strict";
const $=id=>document.getElementById(id), E=(tag,cls,txt)=>{const e=document.createElement(tag);if(cls)e.className=cls;if(txt!=null)e.textContent=txt;return e};
const subjects={
 inf:{title:"Информатика",color:0x5485b8,icon:"⌘"},
 phy:{title:"Физика",color:0x3e9a87,icon:"∿"},
 ai:{title:"Искусственный интеллект",color:0x9372b7,icon:"✳"},
 lit:{title:"Литература",color:0xc77a69,icon:"≋"},
 mg:{title:"Менеджмент",color:0xb29a57,icon:"◇"},
 tool:{title:"Сервисы",color:0x7b91a8,icon:"⊞"},
 cross:{title:"Пересечения",color:0x668d99,icon:"∞"},
 root:{title:"Всё пространство",color:0x83989d,icon:"○"}
};
const rules=[
 ["model","Моделирование",/модел|симуля|эксперимент|виртуальн|кинетик|кинематик|динамик|механик|прогноз|проект|симул|model|simulation/i,"Модель одного объекта можно выразить формулой, графиком, кодом или экспериментом."],
 ["signal","Сигналы и волны",/сигнал|волн|звук|св[её]ртк|дискрет|аудио|audio|signal|частот|колебан|интерферен|дифракц/i,"Физический сигнал измеряется, дискретизируется и обрабатывается алгоритмами."],
 ["vision","Машинное зрение",/оптик|свет|изображ|камер|растр|пиксел|св[её]ртк|cnn|мультимодал|image|vision/i,"Оптическое изображение превращается в цифровые данные и признаки модели."],
 ["vector","Векторы и матрицы",/вектор|матриц|координат|направлен|проекц|embedding|пространств|градиент|перемещен|линейн/i,"Векторы описывают физические величины, данные и представления ИИ."],
 ["electro","Электроника и вычисления",/электр|транзист|логическ.*схем|процессор|вычислен|архитектур|gpu|памят|магнит|схемотех|параллел/i,"Физические процессы в электронных компонентах реализуют цифровые вычисления."],
 ["info","Информация и неопределённость",/информац|энтроп|вероятност|комбинатор|кодирован|кодировки|фано|алфавит|шеннон|softmax|information/i,"Количество информации и неопределённость связаны с кодированием и вероятностными моделями."],
 ["language","Язык и представление",/язык|литератур|текст|токен|ascii|unicode|llm|gpt|transformer|attention|embedding|новелл|книг|чехов|грибоед|бунин|жуков/i,"Один и тот же текст может изучаться как произведение, кодированная последовательность или данные для модели."],
 ["graph","Графы и зависимости",/граф|дерев|связ|сет|пут|файлов|реляцион|зависим|rag|agent|агент/i,"Графы представляют связи объектов, маршруты и зависимости; типы связей различаются."],
 ["opt","Оптимизация и управление",/оптимизац|градиент|обучен|стратег|минимакс|прогноз|управлен|менеджмент|планирован|backprop|autograd/i,"Выбор и улучшение решения требуют критерия, обратной связи и проверки результата."],
 ["data","Данные и алгоритмы",/данн|таблиц|алгоритм|программ|python|логик|числа|счислен|формул|сортиров|циклы|переменн|функци|баз[аы].*данных|нейрон/i,"Данные, структуры и алгоритмы позволяют воспроизводимо решать задачи."],
 ["measure","Измерение и проверка",/измерен|энерг|давлен|физик|практикум|экзамен|провер|тест|задач|точност|ошиб|погрешност|experiment|quiz/i,"Измерения, тесты и сравнение с эталоном проверяют модель и результат."]
];
const names=Object.fromEntries(rules.map(r=>[r[0],r[1]]));
const toTags=(r)=>rules.filter(t=>t[2].test([r.title,r.theme,r.description,r.section].filter(Boolean).join(" "))).map(t=>t[0]);
const norm=s=>String(s||"").toLowerCase().replace(/ё/g,"е").replace(/[^a-zа-я0-9]+/g," ").trim();
const safeUrl=s=>{try{const u=new URL(s);return (u.protocol==="https:"||u.protocol==="http:")&&(u.hostname==="alterna-edu.ru"||u.hostname.endsWith(".alterna-edu.ru"))&&!u.username&&!u.password?u.href:null}catch{return null}};
const keyUrl=s=>{const u=new URL(s);u.hash="";u.search="";return u.origin+u.pathname.replace(/\/+$/,"")};
const slug=s=>encodeURIComponent(s);
const storage={get(k,d){try{return JSON.parse(localStorage.getItem("sui04:"+k))??d}catch{return d}},set(k,v){try{localStorage.setItem("sui04:"+k,JSON.stringify(v))}catch{}}};
let data=[], nodes=new Map(), leafCache=new Map(), stats={}, seed, generated=null, loaded=false;
let history=["root"], pins=storage.get("pins",[]), hidden=new Set(storage.get("hidden",[])), prefs=Object.assign({motion:!matchMedia("(prefers-reduced-motion: reduce)").matches,links:false,select:false},storage.get("prefs",{}));
let page=0, items=[], visibleEdges=[], venn=null, cam={x:0,y:0,z:1}, W=1,H=1, transition=null, lastTime=0, selectedId=null, menuId=null, pointerMap=new Map(), gesture=null, wheelTimer=0, longTimer=0, toastTimer=0;
let engine=null, T=null, renderer=null, camera=null, world=null, meshLayer=null, edgeCtx=null, edgeCanvas=null, dpr=1, lastBuild=0, animationFrame=0, readerId=null;
const node=id=>nodes.get(id), current=()=>node(history[history.length-1])||node("root");
function group(id,title,subject,parent,extra={}){if(nodes.has(id))return node(id);const n={id,title,subject,parent,kind:"group",children:[],tags:[],...extra};nodes.set(id,n);if(parent&&node(parent))node(parent).children.push(id);return n}
function origin(id){let n=node(id),seen=new Set(),a=[];while(n&&!seen.has(n.id)){seen.add(n.id);a.unshift(n.title);n=node(n.parent)}return a}
function pathFor(id){const n=node(id);if(n?.vennZone)return "Alterna / Пересечения / "+n.title;return origin(id).join(" / ")}
function sectionKey(r){if(r.section)return norm(r.section);if(r.url){try{const u=new URL(r.url);let p=u.pathname.split("/").filter(Boolean);if(/^(informatics|physics|literature|ai)$/i.test(p[0]||""))p.shift();return norm(p[0]||"")}catch{}}return ""}
function classify(r){if(r.theme)return r.theme;const s=norm((r.title||"")+" "+(r.section||"")+" "+(r.description||""));const tests={inf:[["Компьютер и сети",/компьютер|архитектур|памят|операцион|файл|браузер|протокол|сет|интернет|ip |dns|parallel|сборк|параллел/],["Информация и кодирование",/кодирован|счислен|алфавит|фано|информац|ascii|unicode|entropy|энтроп/],["Логика и структуры",/граф|логик|дерев|карно|схем|булев|днф|кнф/],["Медиа и модели",/изображ|аудио|звук|модел|видео|перифери/],["Офис и данные",/таблиц|презентац|документ|офис|баз[аы].*данн|office|spreadsheets|данных/]],phy:[["Тепловые явления",/тепл|молекул|терм|агрегат/],["Электричество и поля",/электр|магнит|ток|поле|цеп/],["Волны и оптика",/оптик|свет|волн|интерферен|дифракц|поляризац|звук/],["Квантовый мир и космос",/квант|атом|ядер|космо|вселенн/]],ai:[["Языковые модели",/токен|llm|текст|attention|transformer|gpt|embedding|inference|квантизац/],["Агентные системы",/rag|агент|agent|tools|мультимодал|систем/],["Математика",/вектор|матриц|производн|градиент|вероятн|оптимизац|регресси|ml|математ/]],lit:[],mg:[],tool:[]};for(const [name,re] of tests[r.subject]||[])if(re.test(s))return name;return ({inf:"Программирование",phy:"Измерения и механика",ai:"Нейронные сети",lit:"Интерактивные книги",mg:"Управление",tool:"Сервисы"})[r.subject]||"Материалы"}
function combineCatalog(s,g){
 const out=[],byUrl=new Map(), aliases=g?.aliases||{}, crawled=new Map();
 for(const x of g?.rows||[]){const url=safeUrl(x.url);if(url)crawled.set(keyUrl(url),{...x,url,verified:true,kind:x.kind||"page"});}
 for(const raw of s.rows||[]){if(!subjects[raw.subject])continue;let r={...raw};if(r.url){r.url=safeUrl(r.url);if(!r.url)continue;const k=keyUrl(r.url);const mapped=safeUrl(aliases[r.url]||aliases[k]);const found=crawled.get(mapped?keyUrl(mapped):k);if(mapped)r.url=mapped;if(found){r={...r,...found,theme:r.theme,chapter:r.chapter||found.chapter,source:r.source,kind:r.kind==="chapter"?"chapter":found.kind};crawled.delete(keyUrl(found.url));} const kr=keyUrl(r.url);if(byUrl.has(kr))continue;byUrl.set(kr,true);out.push(r)}else{out.push({...r,url:null,kind:"topic"})}}
 for(const r of crawled.values())if(subjects[r.subject]&&!byUrl.has(keyUrl(r.url))){byUrl.set(keyUrl(r.url),true);out.push(r)}
 const directNames=new Set(out.filter(r=>r.url).map(r=>r.subject+"|"+norm(r.title)));
 return out.filter(r=>r.url||!directNames.has(r.subject+"|"+norm(r.title)));
}
function rebuild(){
 nodes=new Map();leafCache.clear();data=combineCatalog(seed,generated);
 group("root",subjects.root.title,"root",null);
 for(const id of Object.keys(subjects).filter(x=>!["root","cross"].includes(x)))group("s:"+id,subjects[id].title,id,"root");
 group("s:cross",subjects.cross.title,"cross","root",{description:"Смысловые маршруты между учебниками. Эти связи предложены алгоритмом и требуют методической проверки."});
 // Reuse course group names from the inventory for crawler pages within chapters.
 const sectionMap=new Map();for(const r of data.filter(r=>r.url)){const sk=sectionKey(r);if(!sk)continue;const k=r.subject+"|"+sk;const path=new URL(r.url).pathname.split("/").filter(Boolean);if(/^(informatics|physics|literature|ai)$/i.test(path[0]||""))path.shift();const old=sectionMap.get(k);if(r.kind==="chapter"||(!old&&path.length===1))sectionMap.set(k,{...r,theme:r.theme||classify(r)})}
 const buckets=new Map();
 for(const r0 of data){if(!subjects[r0.subject]||r0.subject==="root"||r0.subject==="cross")continue;const r={...r0};const k=r.subject+"|"+sectionKey(r);const chapter=sectionMap.get(k);r.theme=r.theme||chapter?.theme||classify(r);const key=r.subject+"|"+r.theme;const list=buckets.get(key)||[];list.push(r);buckets.set(key,list)}
 for(const [key,arr] of buckets){const subject=arr[0].subject,theme=arr[0].theme,gid="g:"+slug(key);group(gid,theme,subject,"s:"+subject);
  const subs=new Map();for(const r of arr){const k=sectionKey(r);const a=subs.get(k)||[];a.push(r);subs.set(k,a)}
  for(const [k,a] of subs){let parent=gid;const ch=sectionMap.get(subject+"|"+k);if(k&&a.length>1&&a.some(x=>x.url)){parent="c:"+slug(key+"|"+k);group(parent,ch?.title||a[0].section||a[0].title,subject,gid,{description:"Материалы одного раздела",url:ch?.url||null})}
   for(const r of a){const id=r.url?"p:"+keyUrl(r.url):"t:"+slug(r.subject+"|"+r.theme+"|"+r.title);if(nodes.has(id))continue;const n={...r,id,parent,children:[],tags:toTags(r)};nodes.set(id,n);node(parent).children.push(id)}
  }
 }
 for(const rule of rules){const [id,title,,why]=rule;const candidates=[...nodes.values()].filter(n=>n.kind!=="group"&&n.tags.includes(id));if(candidates.length<2)continue;const g=group("x:"+id,title,"cross","s:cross",{description:why,tags:[id],virtual:true});const bySubject=new Map();for(const n of candidates){const a=bySubject.get(n.subject)||[];a.push(n.id);bySubject.set(n.subject,a)}for(const [subject,ids] of bySubject){const sub=group(g.id+":"+subject,subjects[subject].title,subject,g.id,{virtual:true,tags:[id],description:why});sub.children=ids;}}
 const done=new Set();function aggregate(id,active=new Set()){const n=node(id);if(!n||active.has(id))return [];if(done.has(id))return n.tags;const next=new Set(active).add(id);if(n.kind==="group"){const tags=new Set(n.tags);for(const c of n.children)for(const t of aggregate(c,next))tags.add(t);n.tags=[...tags]}done.add(id);return n.tags}
 aggregate("root");createVennZones(["s:inf","s:phy","s:ai"],"root");pins=pins.filter(p=>node(p.id));hidden=new Set([...hidden].filter(id=>node(id)));refreshContext();
 history=history.filter(id=>node(id));if(!history.length)history=["root"];
 stats={urls:data.filter(r=>r.url).length,topics:data.filter(r=>!r.url).length,verified:data.filter(r=>r.verified).length,mode:generated?"crawl":"seed",date:generated?.date||seed.date};loaded=true;
}
function leaves(id,seen){const top=!seen;if(top&&leafCache.has(id))return leafCache.get(id);seen=seen||new Set();if(seen.has(id))return [];seen.add(id);const n=node(id);if(!n)return [];const out=n.kind!=="group"?[n]:n.children.flatMap(x=>leaves(x,seen));if(top)leafCache.set(id,out);return out}
function refreshContext(){leafCache.delete("context");const g=group("context","Закреплённые пространства","cross",null,{virtual:true,description:"Объединение сохранённых путей без копирования объектов."});g.children=pins.map(p=>p.id);g.tags=[...new Set(g.children.flatMap(id=>node(id)?.tags||[]))]}
function createVennZones(ids,scope){
 const sets=ids.map(id=>({id,tag:new Set(node(id)?.tags||[]),objects:new Set(leaves(id).map(n=>n.id))}));
 const masks=new Map();
 const membership=(value,key)=>sets.reduce((mask,s,i)=>mask|(s[key].has(value)?1<<i:0),0);
 const allObjects=[...new Set(sets.flatMap(s=>[...s.objects]))];
 for(let mask=1;mask<(1<<ids.length);mask++){
  const members=ids.filter((_,i)=>mask&(1<<i));if(members.length<2)continue;
  const tags=rules.map(r=>r[0]).filter(t=>membership(t,"tag")===mask);
  const commonObjects=allObjects.filter(id=>membership(id,"objects")===mask);
  const id="venn:"+scope+":"+ids.map(slug).join("|")+":"+mask;
  const title=members.map(id=>node(id)?.title||id).join(" ∩ ");
  const n=group(id,title,"cross",null,{virtual:true,vennZone:true});
  n.children=[];n.tags=tags;n.zone={scope,ids:members,mask,tags,commonObjects,empty:!tags.length&&!commonObjects.length};
  n.description="Точное пересечение смысловых категорий выбранных областей в пределах этой диаграммы. "+(tags.length?tags.length+" общих категорий. ":"")+(commonObjects.length?commonObjects.length+" общих объектов. ":"")+"Связи по категориям предложены алгоритмом и требуют проверки; площадь пересечения не показывает количество материалов.";
  leafCache.delete(id);
  const candidates=[...new Set(members.flatMap(m=>leaves(m).map(x=>x.id)))];
  for(const tag of tags){
   const tid=id+":tag:"+tag;const tg=group(tid,names[tag],"cross",id,{virtual:true,vennChild:true});
   if(!n.children.includes(tid))n.children.push(tid);
   tg.children=candidates.filter(x=>node(x)?.tags.includes(tag));tg.tags=[tag];tg.description=rules.find(r=>r[0]===tag)?.[3]||"";
   leafCache.delete(tid);
  }
  if(commonObjects.length){const mid=id+":objects",m=group(mid,"Общие материалы","cross",id,{virtual:true,vennChild:true,description:"Одни и те же объекты присутствуют в нескольких пространствах."});if(!n.children.includes(mid))n.children.push(mid);m.children=commonObjects;m.tags=[...new Set(commonObjects.flatMap(x=>node(x)?.tags||[]))];leafCache.delete(mid)}
  masks.set(mask,n);
 }
 return masks;
}
function vennSpec(ns){
 const ids=current()?.id==="root"?["s:inf","s:phy","s:ai"]:current()?.id==="context"&&ns.length>=2&&ns.length<=3&&ns.every(n=>n.kind==="group"&&!n.vennZone&&!n.vennChild)?ns.map(n=>n.id):null;
 if(!ids||!ids.every(id=>ns.some(n=>n.id===id)))return null;
 const scope=current().id==="root"?"root":"context";
 const zones=createVennZones(ids,scope);
 if(scope==="context"&&[...zones.values()].every(n=>n.zone.empty))return null;
 return {ids,zones,scope};
}
function vennLayout(ns,spec){
 const count=spec.ids.length,rest=ns.filter(n=>!spec.ids.includes(n.id)),w=W,h=H;
 const top=50,bottom=47,aw=Math.max(100,w-22),ah=Math.max(90,h-top-bottom);
 const wide=rest.length>0&&w>=700&&w/h>1.17;
 const auxR=rest.length?Math.min(wide?63:39,wide?aw*.083:aw/(rest.length*2.35),wide?ah*.21:ah*.15):0;
 const spaceW=wide?aw-4*auxR-24:aw,spaceH=!wide&&rest.length?ah-2*auxR-18:ah;
 const R=Math.max(18,Math.min(spaceW/(count===3?3.42:3.38),spaceH/(count===3?3.22:2.08),190));
 const cx=wide?-(aw-spaceW)/2:0,cy=(top-bottom)/2+(!wide&&rest.length?-(ah-spaceH)/2:0);
 const coords=count===3?[[-.64,-.37],[.64,-.37],[0,.74]]:[[-.64,0],[.64,0]];
 const labelCoords=count===3?[[-1.08,-.77],[1.08,-.77],[0,1.29]]:[[-1.14,0],[1.14,0]];
 const areas=spec.ids.map((id,i)=>({n:node(id),x:cx+coords[i][0]*R,y:cy+coords[i][1]*R,r:R,lx:cx+labelCoords[i][0]*R,ly:cy+labelCoords[i][1]*R,area:true,bit:1<<i}));
 const lensCoords=count===3?{3:[0,-.92],5:[-.68,.51],6:[.68,.51],7:[0,.035]}:{3:[0,0]};
 const lenses=[...spec.zones.entries()].map(([mask,n])=>{const [x,y]=lensCoords[mask];return {n,x:cx+x*R,y:cy+y*R,r:Math.max(14,Math.min(28,R*.24)),lens:true,mask,areaR:R}});
 const others=rest.map((n,i)=>{if(wide){const col=i%2,row=Math.floor(i/2),rows=Math.ceil(rest.length/2),rx=-aw/2+spaceW+12+auxR+(col*2.12*auxR);return {n,x:rx,y:(top-bottom)/2+(row-(rows-1)/2)*auxR*2.35,r:auxR}}return {n,x:(i-(rest.length-1)/2)*aw/rest.length,y:(top-bottom)/2+ah/2-auxR-1,r:auxR}});
 return [...areas,...others,...lenses];
}
function areaHit(p){
 let mask=0;for(const it of items){if(!it.area)continue;const a=it.actual;if(!a)continue;if(Math.hypot(p.x-a.sx,p.y-a.sy)<=it.r*cam.z*a.s)mask|=it.bit;}
 if(mask){if(mask&(mask-1))return items.find(it=>it.lens&&it.mask===mask)||null;return items.find(it=>it.area&&it.bit===mask)||null}
 for(let k=items.length-1;k>=0;k--){const it=items[k],a=it.actual;if(!it.area&&!it.lens&&a&&Math.hypot(p.x-a.sx,p.y-a.sy)<=it.r*cam.z*a.s)return it}
 return null;
}
function openZone(id){const n=node(id);if(n?.zone?.empty){toast("В этой зоне нет отдельных общих категорий. Проверьте тройное пересечение, если оно есть.");return false}return true}

function color(n){return subjects[n.subject]?.color||subjects.root.color}
function symbol(n){return n.kind==="group"?(n.id.startsWith("x:")&&n.subject==="cross"?"∞":subjects[n.subject]?.icon||"○"):n.kind==="topic"?"·":n.kind==="chapter"?"≡":"↗"}
function sizeLabel(n){if(n.vennZone)return n.zone.tags.length+" категорий"+(n.zone.commonObjects.length?" · "+n.zone.commonObjects.length+" объектов":"");if(n.kind==="group"){const a=leaves(n.id);const c=a.filter(x=>x.url).length;return c?c+" ссылок":a.length+" тем"}if(n.kind==="topic")return "тема";return n.kind==="chapter"?"глава":"материал"}
function pinId(id){const n=node(id);if(!n||id==="root"||id==="context")return;if((n.vennZone&&n.zone.scope==="context")||id.startsWith("venn:context:")){toast("Закрепите исходные области или материалы пересечения");return;}if(pins.some(p=>p.id===id)){pins=pins.filter(p=>p.id!==id);toast("Контекст откреплён")}else{if(pins.length>=12){toast("До 12 контекстов одновременно");return}pins.push({id,path:pathFor(id),via:history.map(x=>node(x)?.title).filter(Boolean).join(" / ")});toast("Контекст сохранён")};refreshContext();storage.set("pins",pins);renderPins();for(const it of items)it.el.classList.toggle("pinned",pins.some(p=>p.id===it.id));if(current()?.id==="context")buildScene(false)}
function renderPins(){const el=$("pinList");el.replaceChildren();$("pins").hidden=!pins.length;for(const p of pins){const chip=E("div","chip");const b=E("button","chip-name",node(p.id)?.title||p.path);b.title=p.path+"\nВыбран из: "+p.via;b.onclick=()=>openObject(p.id,true);const x=E("button","", "×");x.title="Открепить";x.setAttribute("aria-label","Открепить "+b.textContent);x.onclick=()=>pinId(p.id);chip.append(b,x);el.append(chip)}$("compare").disabled=pins.length===0}
function relate(a,b){if(!a||!b||a.id===b.id)return null;const A=a.kind==="group"?leaves(a.id):[a],B=b.kind==="group"?leaves(b.id):[b];
 if(A.length*B.length<15000){const urlsB=new Set(B.filter(x=>x.url).map(x=>keyUrl(x.url))),urlsA=new Set(A.filter(x=>x.url).map(x=>keyUrl(x.url)));const linksTo=(list,urls)=>list.some(x=>(x.links||[]).some(l=>{const u=safeUrl(l);return u&&urls.has(keyUrl(u))}));if(linksTo(A,urlsB)||linksTo(B,urlsA))return {type:"link",label:"Гиперссылка сайта",score:100}}
 const shared=a.tags.filter(t=>b.tags.includes(t));if(!shared.length)return null;const score=shared.length+(a.subject!==b.subject?2:0);return {type:"semantic",label:shared.map(t=>names[t]).join(" · "),score,why:rules.find(r=>r[0]===shared[0])?.[3]||""}}
function related(n){const candidates=[];for(const m of nodes.values()){if(m.kind==="group"||m.id===n.id||hidden.has(m.id))continue;const r=relate(n,m);if(r)candidates.push({n:m,r})}return candidates.sort((a,b)=>b.r.score-a.r.score||a.n.title.localeCompare(b.n.title,"ru")).slice(0,12)}
function pathIds(id){let n=node(id),a=[],seen=new Set();while(n&&!seen.has(n.id)){seen.add(n.id);a.unshift(n.id);n=node(n.parent)}return a[0]==="root"?a:["root",...a]}
function openObject(id,jump=false){const n=node(id);if(!n||!openZone(id))return;if(n.kind==="group"){closeSheet();closeSearch();closeReader();const idx=history.lastIndexOf(id);if(idx===history.length-1)return;navigate(jump?pathIds(id):idx>=0?history.slice(0,idx+1):[...history,id],id)}else{selectedId=id;if(safeUrl(n.url))openReader(id);else showObject(id)}}
function navigate(next,target=null,immediate=false){if(!loaded||!next.length||transition)return;const nextId=next[next.length-1];if(!node(nextId))return;const old=items.find(i=>i.id===target);const inward=next.length>history.length;const dest=old&&inward?{x:old.x,y:old.y,z:Math.min(3.3,Math.max(1.6,Math.min(W,H)/(old.r*2.7)))}:{x:cam.x,y:cam.y,z:inward?1.35:.72};const apply=()=>{history=next;page=0;cam={x:0,y:0,z:1};selectedId=null;transition=null;buildScene(!immediate);renderHeader();renderPins()};
 if(!prefs.motion||immediate){apply();return}transition={start:performance.now(),duration:230,from:{...cam},to:dest,finish:apply};}
function back(){if(transition)return;if(history.length>1)navigate(history.slice(0,-1));else resetCamera()}
function home(){if(!loaded)return;closeSheet();closeSearch();closeReader();if(history.length>1)navigate(["root"]);else{page=0;resetCamera();buildScene(false)}}
function resetCamera(){cam={x:0,y:0,z:1};updateZoom()}
function renderHeader(){const n=current();if(!n)return;$("title").textContent=n.id==="root"?"Пространство Alterna":n.title;$("kicker").textContent=n.id==="root"?"УЧИСЬ ЧЕРЕЗ СВЯЗИ":n.id==="context"?"ОБЩИЙ КОНТЕКСТ":(subjects[n.subject]?.title||"ПРОСТРАНСТВО").toUpperCase();
 const root=n.id==="root";const ls=leaves(n.id);const total=ls.filter(x=>x.url).length;$("count").textContent=root?stats.urls+" URL · "+stats.topics+" тем":total+" ссылок · "+ls.filter(x=>!x.url).length+" тем";$("back").disabled=history.length<=1;
 const crumb=$("crumb");crumb.replaceChildren();history.forEach((id,i)=>{if(i>0)crumb.append(E("span","","›"));const b=E("button","",i===0?"Alterna":node(id)?.title||id);b.title=node(id)?.title||id;b.onclick=()=>{if(i<history.length-1)navigate(history.slice(0,i+1))};crumb.append(b)});crumb.scrollLeft=crumb.scrollWidth;
 $("catalogStatus").textContent=stats.mode==="crawl"?"Индекс: "+stats.verified+" проверенных URL":"Стартовый индекс · "+stats.urls+" URL";$("catalogStatus").title=(generated?.note||seed.note||"")+"\n"+stats.date;
 $("relationsBtn").setAttribute("aria-pressed",String(prefs.links));$("selectBtn").setAttribute("aria-pressed",String(prefs.select));}
function maxPageSize(){return current()?.id==="root"?7:W<560?6:9}
function layout(ns){const w=W,h=H,top=55,bottom=50,aw=Math.max(100,w-20),ah=Math.max(90,h-top-bottom),cy=(top-bottom)/2;const n=ns.length;if(!n)return [];
 if(current()?.id==="root"&&n===7&&w>=780&&h>=440){
  const hero=ns.find(x=>x.id==="s:cross"),other=ns.filter(x=>x!==hero);const r=Math.min(aw*.086,ah*.135),hr=Math.min(aw*.14,ah*.19);const ex=Math.min(aw*.34,aw/2-r-12),ey=Math.min(ah*.36,ah/2-r-2);return ns.map(x=>{if(x===hero)return {x:0,y:cy,r:hr};const i=other.indexOf(x),a=-Math.PI/2+i*Math.PI/3;return {x:Math.cos(a)*ex,y:cy+Math.sin(a)*ey,r}})}
 if(n===1)return [{x:0,y:cy,r:Math.max(28,Math.min(aw*.27,ah*.36,150))}];
 let best=null;const minCols=w<450?1:2,maxCols=Math.min(n,w<560?3:5);for(let c=minCols;c<=maxCols;c++){const rws=Math.ceil(n/c),cw=aw/c,ch=ah/rws,rad=Math.min(cw,ch)*.435;const score=rad-(rws*c-n)*1.5;if(!best||score>best.score)best={c,rws,cw,ch,rad,score}}
 const {c,rws,cw,ch,rad}=best;return ns.map((x,i)=>{const row=Math.floor(i/c),col=i%c,num=Math.min(c,n-row*c),d=(i%3===0?1.045:i%3===1?.96:1);return {x:(col-(num-1)/2)*cw,y:cy+(row-(rws-1)/2)*ch+Math.sin(i*2.7)*Math.min(6,ch*.035),r:Math.max(16,Math.min(rad*d,130))}})
}
function makeButton(n,r){const b=E("button","bubble");b.type="button";b.dataset.id=n.id;b.title=n.title+" · "+sizeLabel(n)+"\nУдерживайте для действий";b.setAttribute("aria-label",n.title+", "+sizeLabel(n));b.style.setProperty("--bubble","#"+color(n).toString(16).padStart(6,"0"));const diam=2*r;b.style.setProperty("--diam",diam+"px");b.style.setProperty("--fs",Math.max(10,Math.min(17,r*.23))+"px");b.style.setProperty("--small",Math.max(8,Math.min(12,r*.17))+"px");b.style.setProperty("--sym",Math.max(13,Math.min(28,r*.36))+"px");b.append(E("span","symbol",symbol(n)),E("span","label",n.title),E("span","sub",sizeLabel(n)),E("span","pin-dot","✓"));b.classList.toggle("pinned",pins.some(p=>p.id===n.id));b.addEventListener("keydown",ev=>{if(ev.key==="ContextMenu"||(ev.shiftKey&&ev.key==="F10")){ev.preventDefault();showObject(n.id)}else if(ev.key==="Enter"||ev.key===" "){ev.preventDefault();activate(n.id)}});b.addEventListener("click",ev=>{if(ev.detail===0&&!transition)activate(n.id)});return b}
function decorateVennButton(el,coord){if(coord.area){el.classList.add("area-label");const compact=coord.r<65;el.classList.toggle("compact",compact);el.style.setProperty("--label-width",Math.max(compact?39:60,coord.r*(compact?1.12:1.25))+"px");el.style.setProperty("--label-font",Math.max(10,Math.min(20,coord.r*.19))+"px");const shortNames={"s:ai":"ИИ","s:inf":"Инф.","s:phy":"Физ."};if(coord.n.id==="s:ai"||(compact&&shortNames[coord.n.id]))el.querySelector(".label").textContent=shortNames[coord.n.id];el.querySelector(".sub").textContent=sizeLabel(coord.n);}else if(coord.lens){const n=coord.n;el.classList.add("lens-label");el.classList.toggle("empty",n.zone.empty);el.replaceChildren(E("span","lens-number",n.zone.empty?"–":String(n.zone.tags.length||n.zone.commonObjects.length)),E("span","lens-word",n.zone.empty?"нет":n.zone.tags.length?"тем":"мат."));el.title=n.title+" · "+sizeLabel(n);el.setAttribute("aria-label",el.title);el.classList.toggle("compact",coord.areaR<65);el.style.setProperty("--lens-size",Math.max(coord.areaR<65?23:34,Math.min(55,coord.areaR*.48))+"px");}return el}
function disposeMesh(it){if(!it.mesh)return;it.mesh.traverse(o=>{if(o.isMesh&&o.material&&!o.material.userData.shared)o.material.dispose()});meshLayer?.remove(it.mesh);it.mesh=null}
function buildScene(animate=true){if(!loaded)return;for(const it of items)disposeMesh(it);items=[];$("labels").replaceChildren();const n=current(),children=n.children.filter(id=>node(id)&&!hidden.has(id));const cap=maxPageSize(),np=Math.max(1,Math.ceil(children.length/cap));page=Math.min(page,np-1);const ns=children.slice(page*cap,(page+1)*cap).map(node);venn=vennSpec(ns);const coords=venn?vennLayout(ns,venn):layout(ns).map((pos,i)=>({...pos,n:ns[i]}));lastBuild=performance.now();
 $("stage").classList.toggle("venn-mode",!!venn);$("vennHint").hidden=!venn;
 coords.forEach((pos,i)=>{const x=pos.n,el=decorateVennButton(makeButton(x,pos.r),pos);$("labels").append(el);const intro=animate&&prefs.motion;const factor=intro?(venn?.72:.18):1;const it={...pos,id:x.id,n:x,el,startX:pos.x*factor,startY:pos.y*factor,startScale:intro?(venn?.72:.24):1,mesh:null,index:i};items.push(it);if(engine==="three"&&!it.lens)addMesh(it)});
 $("pagination").hidden=np<=1;$("pageCount").textContent=(page+1)+" / "+np;$("prev").disabled=page===0;$("next").disabled=page===np-1;$("loader").hidden=ns.length>0;$("loader").textContent=ns.length?"":"Здесь пока нет видимых объектов. Можно вернуться назад или восстановить скрытые элементы в настройках.";buildEdges();renderHeader();updateZoom()}
function buildEdges(){visibleEdges=[];if(!prefs.links&&current()?.id!=="context")return;const candidates=[];for(let i=0;i<items.length;i++)for(let j=i+1;j<items.length;j++){if(items[i].lens||items[j].lens||(items[i].area&&items[j].area))continue;const r=relate(items[i].n,items[j].n);if(r)candidates.push({a:items[i],b:items[j],...r})}candidates.sort((a,b)=>b.score-a.score);visibleEdges=candidates.slice(0,12)}
let sphereGeom,ringGeom,shadowGeom,shadowMat,areaGeom,areaRimGeom;
function addMesh(it){if(!T||!meshLayer||it.lens)return;const n=it.n,r=it.r,g=new T.Group();const c=new T.Color(color(n));const pale=c.clone().lerp(new T.Color(0xffffff),.33);
 if(it.area){
  const disc=new T.Mesh(areaGeom,new T.MeshBasicMaterial({color:c,transparent:true,opacity:.22,depthWrite:false,toneMapped:false,side:T.DoubleSide}));disc.scale.setScalar(r);disc.renderOrder=1;g.add(disc);
  const ring=new T.Mesh(areaRimGeom,new T.MeshBasicMaterial({color:c,transparent:true,opacity:.77,depthWrite:false,toneMapped:false,side:T.DoubleSide}));ring.scale.setScalar(r);ring.position.z=.2;ring.renderOrder=2;g.add(ring);
  meshLayer.add(g);it.mesh=g;return;
 }
 const mat=new T.MeshPhysicalMaterial({color:pale,roughness:.48,metalness:.005,clearcoat:.22,clearcoatRoughness:.45,transparent:false});
 const sphere=new T.Mesh(sphereGeom,mat);sphere.scale.setScalar(r);g.add(sphere);
 const rim=new T.Mesh(ringGeom,new T.MeshBasicMaterial({color:c,transparent:true,opacity:.23,depthWrite:false,side:T.DoubleSide}));rim.scale.setScalar(r);rim.position.z=2;g.add(rim);
 if(shadowMat){const sh=new T.Mesh(shadowGeom,shadowMat);sh.scale.set(r*2.7,r*2.3,1);sh.position.set(0,-r*.22,-r-4);g.add(sh)}
 if(n.kind==="group"){const count=Math.min(5,n.children.length);for(let k=0;k<count;k++){const a=(k-(count-1)/2)*.34,sub=node(n.children[k]);const rr=r*(.075+(k%2)*.018);const small=new T.Mesh(sphereGeom,new T.MeshPhysicalMaterial({color:new T.Color(sub?color(sub):color(n)).lerp(new T.Color(0xffffff),.25),roughness:.34,clearcoat:.5}));small.scale.setScalar(rr);small.position.set(Math.sin(a)*r*.83,Math.cos(a)*r*.78,r*.67);small.userData.orbit=k;g.add(small)}}
 meshLayer.add(g);it.mesh=g;}
function prepareEdges(){if(edgeCanvas)return;edgeCanvas=E("canvas");edgeCanvas.setAttribute("aria-hidden","true");$("scene").prepend(edgeCanvas);edgeCanvas.style.position="absolute";edgeCanvas.style.inset="0";edgeCanvas.style.pointerEvents="none";edgeCtx=edgeCanvas.getContext("2d");resize()}
async function initEngine(){try{const mod=await import("https://cdn.jsdelivr.net/npm/three@0.180.0/build/three.module.js");T=mod;renderer=new T.WebGLRenderer({alpha:true,antialias:true,powerPreference:"high-performance"});renderer.setClearColor(0x000000,0);renderer.setPixelRatio(Math.min(devicePixelRatio||1,2));renderer.outputColorSpace=T.SRGBColorSpace;renderer.toneMapping=T.ACESFilmicToneMapping;renderer.toneMappingExposure=1.1;renderer.domElement.style.position="absolute";renderer.domElement.style.inset="0";renderer.domElement.style.pointerEvents="none";$("scene").append(renderer.domElement);
 world=new T.Scene();camera=new T.OrthographicCamera(-W/2,W/2,H/2,-H/2,.1,3000);world.add(new T.HemisphereLight(0xffffff,0xa7b0aa,1.65));const key=new T.DirectionalLight(0xffffff,2.1);key.position.set(-450,650,850);world.add(key);const fill=new T.DirectionalLight(0xe0e8ef,1.0);fill.position.set(650,-250,450);world.add(fill);meshLayer=new T.Group();world.add(meshLayer);sphereGeom=new T.SphereGeometry(1,36,24);ringGeom=new T.RingGeometry(1.004,1.016,64);areaGeom=new T.CircleGeometry(1,96);areaRimGeom=new T.RingGeometry(.992,1.008,96);shadowGeom=new T.PlaneGeometry(1,1);
 const cn=E("canvas");cn.width=cn.height=128;const ctx=cn.getContext("2d"),grad=ctx.createRadialGradient(64,64,2,64,64,64);grad.addColorStop(0,"rgba(57,84,104,.19)");grad.addColorStop(.55,"rgba(57,84,104,.08)");grad.addColorStop(1,"rgba(57,84,104,0)");ctx.fillStyle=grad;ctx.fillRect(0,0,128,128);shadowMat=new T.MeshBasicMaterial({map:new T.CanvasTexture(cn),transparent:true,depthWrite:false});shadowMat.userData.shared=true;
 renderer.setSize(W,H,false);engine="three";document.body.classList.add("webgl");renderer.domElement.addEventListener("webglcontextlost",e=>{e.preventDefault();engine="canvas";document.body.classList.remove("webgl");renderer.domElement.hidden=true;toast("WebGL недоступен: резервный интерфейс")});renderer.domElement.addEventListener("webglcontextrestored",()=>{engine="three";document.body.classList.add("webgl");renderer.domElement.hidden=false;resize()});resize();for(const it of items)if(!it.mesh&&!it.lens)addMesh(it);
 }catch(e){engine="canvas";document.body.classList.remove("webgl");console.warn("Three.js fallback",e);toast("WebGL не загрузился · работает резервный режим")}}
function resize(){const rect=$("stage").getBoundingClientRect();const nw=Math.max(1,Math.round(rect.width)),nh=Math.max(1,Math.round(rect.height));if(nw===W&&nh===H&&edgeCanvas&&edgeCanvas.width>1&&(!renderer||renderer.domElement.width>1))return;W=nw;H=nh;dpr=Math.min(devicePixelRatio||1,2);if(edgeCanvas){edgeCanvas.width=W*dpr;edgeCanvas.height=H*dpr;edgeCanvas.style.width=W+"px";edgeCanvas.style.height=H+"px"}if(renderer&&camera){renderer.setSize(W,H,false);camera.left=-W/2;camera.right=W/2;camera.top=H/2;camera.bottom=-H/2;camera.updateProjectionMatrix()}if(loaded)buildScene(false)}
function smooth(t){return 1-Math.pow(1-Math.max(0,Math.min(1,t)),3)}
function drawFrame(now){animationFrame=requestAnimationFrame(drawFrame);if(document.hidden)return;if(now-lastTime<(prefs.motion?(W<560?24:15):48))return;lastTime=now;if(transition){const tr=transition,t=smooth((now-tr.start)/tr.duration);cam.x=tr.from.x+(tr.to.x-tr.from.x)*t;cam.y=tr.from.y+(tr.to.y-tr.from.y)*t;cam.z=tr.from.z+(tr.to.z-tr.from.z)*t;if(t>=1)tr.finish()}
 const u=prefs.motion?smooth((now-lastBuild)/390):1;
 const actual=new Map();for(const it of items){const drift=prefs.motion&&!transition&&!it.area&&!it.lens?Math.sin(now*.0014+it.index*1.7)*1.2:0;const x=it.startX+(it.x-it.startX)*u,y=it.startY+(it.y-it.startY)*u+drift,s=it.startScale+(1-it.startScale)*u;const sx=(x-cam.x)*cam.z+W/2,sy=(y-cam.y)*cam.z+H/2;const lx=sx+((it.lx??it.x)-it.x)*s*cam.z,ly=sy+((it.ly??it.y)-it.y)*s*cam.z;it.actual={sx,sy,s};actual.set(it,it.actual);it.el.style.transform="translate3d("+lx+"px,"+ly+"px,0) translate(-50%,-50%) scale("+(s*cam.z)+")";it.el.style.opacity=String(Math.min(1,.35+u));if(it.mesh){it.mesh.position.set(x,-y,0);it.mesh.scale.setScalar(s);for(const m of it.mesh.children)if(m.userData.orbit!=null&&prefs.motion){const k=m.userData.orbit;m.position.z=it.r*(.67+.025*Math.sin(now*.0018+k))}}}
 if(edgeCtx){edgeCtx.setTransform(dpr,0,0,dpr,0,0);edgeCtx.clearRect(0,0,W,H);if(venn&&engine!=="three"){for(const it of items.filter(x=>x.area)){const a=actual.get(it);if(!a)continue;const col="#"+color(it.n).toString(16).padStart(6,"0");edgeCtx.beginPath();edgeCtx.arc(a.sx,a.sy,it.r*a.s*cam.z,0,Math.PI*2);edgeCtx.fillStyle=col+"37";edgeCtx.fill();edgeCtx.lineWidth=1.5;edgeCtx.strokeStyle=col+"bc";edgeCtx.stroke()}}edgeCtx.lineWidth=1.4;for(const e of visibleEdges){const a=actual.get(e.a),b=actual.get(e.b);if(!a||!b)continue;const dx=b.sx-a.sx,dy=b.sy-a.sy,dist=Math.hypot(dx,dy);if(!dist)continue;const x1=a.sx+dx/dist*e.a.r*cam.z*a.s,y1=a.sy+dy/dist*e.a.r*cam.z*a.s,x2=b.sx-dx/dist*e.b.r*cam.z*b.s,y2=b.sy-dy/dist*e.b.r*cam.z*b.s;edgeCtx.beginPath();edgeCtx.moveTo(x1,y1);edgeCtx.quadraticCurveTo((x1+x2)/2-dy*.10,(y1+y2)/2+dx*.10,x2,y2);edgeCtx.setLineDash(e.type==="link"?[]:[4,5]);edgeCtx.strokeStyle=e.type==="link"?"rgba(43,105,117,.75)":"rgba(82,126,133,.48)";edgeCtx.stroke()}edgeCtx.setLineDash([])}
 if(engine==="three"&&renderer&&camera){camera.position.set(cam.x,-cam.y,1000);camera.lookAt(cam.x,-cam.y,0);if(camera.zoom!==cam.z){camera.zoom=cam.z;camera.updateProjectionMatrix()}renderer.render(world,camera)}
 updateZoom();}
function updateZoom(){const label=Math.round(cam.z*100)+"%";if($("zoomPct").textContent!==label)$("zoomPct").textContent=label}
function nearest(x,y){const hit=areaHit({x,y});if(hit)return hit;let best=null,dist=Infinity;for(const it of items){if(it.lens)continue;const sx=(it.x-cam.x)*cam.z+W/2,sy=(it.y-cam.y)*cam.z+H/2,d=Math.hypot(x-sx,y-sy);if(d<dist){best=it;dist=d}}return best}
function point(e){const r=$("stage").getBoundingClientRect();return {x:e.clientX-r.left,y:e.clientY-r.top}}
function activate(id){if(!loaded||transition||!node(id)||!openZone(id))return;if(prefs.select)pinId(id);else openObject(id)}
function zoomAt(f,x,y,semantic=true){if(transition||!loaded)return;const near=nearest(x,y);const nz=Math.min(2.2,Math.max(.58,cam.z*f));const old=cam.z;cam.x+=(x-W/2)*(1/old-1/nz);cam.y+=(y-H/2)*(1/old-1/nz);cam.z=nz;if(semantic&&nz>1.31&&near){if(near.n.kind==="group")openObject(near.id);else{showObject(near.id);resetCamera()}}else if(semantic&&nz<.78&&history.length>1)back();updateZoom()}
function zoomButton(dir){if(dir<0&&cam.z<1.1&&history.length>1){back();return}const it=items.find(i=>i.id===selectedId)||nearest(W/2,H/2);if(dir>0&&it){zoomAt(1.45,(it.x-cam.x)*cam.z+W/2,(it.y-cam.y)*cam.z+H/2)}else zoomAt(.76,W/2,H/2)}
function stopLong(){clearTimeout(longTimer);longTimer=0}
const stage=$("stage");
stage.addEventListener("pointerdown",e=>{if(!loaded||transition||e.target.closest(".stage-tools,.zoom-tools,.pagination"))return;if(e.button!==0&&e.pointerType==="mouse")return;const p=point(e),id=e.target.closest(".bubble")?.dataset.id||areaHit(p)?.id||null;pointerMap.set(e.pointerId,p);try{stage.setPointerCapture(e.pointerId)}catch{};if(pointerMap.size===2){stopLong();const [a,b]=[...pointerMap.values()];gesture={kind:"pinch",dist:Math.hypot(a.x-b.x,a.y-b.y)||1,base:{...cam},center:{x:(a.x+b.x)/2,y:(a.y+b.y)/2},moved:true};return}
 if(pointerMap.size>2)return;gesture={kind:"single",id,start:p,last:p,base:{...cam},moved:false,held:false,pointer:e.pointerId};if(id)longTimer=setTimeout(()=>{if(gesture?.kind==="single"&&!gesture.moved){gesture.held=true;showObject(id);if(navigator.vibrate)try{navigator.vibrate(12)}catch{}}},520);});
stage.addEventListener("pointermove",e=>{if(!pointerMap.has(e.pointerId)||!gesture)return;const p=point(e);pointerMap.set(e.pointerId,p);if(gesture.kind==="pinch"&&pointerMap.size>=2){const [a,b]=[...pointerMap.values()],d=Math.hypot(a.x-b.x,a.y-b.y)||1,mid={x:(a.x+b.x)/2,y:(a.y+b.y)/2};const g=gesture,nz=Math.min(2.2,Math.max(.58,g.base.z*d/g.dist));cam.z=nz;cam.x=g.base.x+(g.center.x-W/2)/g.base.z-(mid.x-W/2)/nz;cam.y=g.base.y+(g.center.y-H/2)/g.base.z-(mid.y-H/2)/nz;g.mid=mid;return}if(gesture.kind==="single"&&gesture.pointer===e.pointerId&&!gesture.held){const dx=p.x-gesture.start.x,dy=p.y-gesture.start.y;if(Math.hypot(dx,dy)>9){gesture.moved=true;stopLong()}if(gesture.moved){cam.x=gesture.base.x-dx/cam.z;cam.y=gesture.base.y-dy/cam.z}gesture.last=p}});
function pointerEnd(e,cancel=false){if(!pointerMap.has(e.pointerId))return;pointerMap.delete(e.pointerId);stopLong();if(!gesture)return;if(gesture.kind==="pinch"){if(pointerMap.size===0){const g=gesture;gesture=null;if(!cancel){if(cam.z>1.31){const p=g.mid||g.center,it=nearest(p.x,p.y);if(it)openObject(it.id)}else if(cam.z<.78&&history.length>1)back();else if(cam.z<.78)resetCamera()}}return}
 const g=gesture;gesture=null;if(!cancel&&!g.held&&!g.moved){if(g.id)activate(g.id);else{selectedId=null;back()}}}
stage.addEventListener("pointerup",e=>pointerEnd(e));stage.addEventListener("pointercancel",e=>pointerEnd(e,true));stage.addEventListener("contextmenu",e=>{const id=e.target.closest(".bubble")?.dataset.id||areaHit(point(e))?.id;if(id){e.preventDefault();stopLong();showObject(id)}});
stage.addEventListener("wheel",e=>{if(e.target.closest(".stage-tools,.zoom-tools,.pagination"))return;e.preventDefault();if(transition)return;clearTimeout(wheelTimer);const p=point(e);zoomAt(Math.exp(-Math.max(-180,Math.min(180,e.deltaY))*.0023),p.x,p.y,false);wheelTimer=setTimeout(()=>{if(cam.z>1.31){const it=nearest(p.x,p.y);if(it)openObject(it.id)}else if(cam.z<.78&&history.length>1)back();else if(cam.z<.78)resetCamera()},130)},{passive:false});
function showSheet(type,title,path){$("sheetType").textContent=type;$("sheetTitle").textContent=title;$("sheetPath").textContent=path||"";$("sheetContent").replaceChildren();$("sheetBackdrop").hidden=false;$("sheet").hidden=false;$("sheet").scrollTop=0;return $("sheetContent")}
function closeSheet(){$("sheet").hidden=true;$("sheetBackdrop").hidden=true;menuId=null}
function action(label,icon,fn){const b=E("button");b.append(E("span","act-icon",icon),E("span","",label));b.onclick=fn;return b}
function linkAction(label,icon,url){const a=E("a");a.href=url;a.target="_blank";a.rel="noopener noreferrer";a.append(E("span","act-icon",icon),E("span","",label));return a}
function openReader(id){const n=node(id),url=safeUrl(n?.url);if(!url){showObject(id);return}closeSheet();closeSearch();readerId=id;$("readerTitle").textContent=n.title;$("readerPath").textContent=pathFor(id);$("readerExternal").href=url;$("reader").hidden=false;$("readerFrame").src=url;$("readerPin").textContent=pins.some(p=>p.id===id)?"✓ Закреплено":"⊕ Закрепить";$("readerClose").focus()}
function closeReader(){if($("reader").hidden)return;$("reader").hidden=true;$("readerFrame").src="about:blank";readerId=null}
function showObject(id){const n=node(id);if(!n)return;menuId=id;selectedId=id;closeSearch();const isGroup=n.kind==="group",url=safeUrl(n.url),source=safeUrl(n.source);
 const c=showSheet(n.vennZone?"Пересечение":isGroup?"Пространство":n.kind==="topic"?"Тематический ориентир":"Материал",n.title,pathFor(id));const acts=E("div","actions");
 if(isGroup&&!n.zone?.empty)acts.append(action("Войти","↳",()=>openObject(id)));
 if(url){if(!isGroup)acts.append(action("Читать","□",()=>openReader(id)));acts.append(linkAction("Открыть сайт","↗",url))}else if(!isGroup&&source)acts.append(linkAction("Оглавление","↗",source));
 if(!n.zone?.empty&&!id.startsWith("venn:context:"))acts.append(action(pins.some(p=>p.id===id)?"Открепить":"Закрепить","⊕",()=>{pinId(id);showObject(id)}));
 if(!n.zone?.empty)acts.append(action("Связи","∞",()=>{showRelated(id)}));
 if(!n.vennZone)acts.append(action("Скрыть","−",()=>{hidden.add(id);storage.set("hidden",[...hidden]);if(pins.some(p=>p.id===id))pinId(id);closeSheet();buildScene(false);toast("Скрыто только в SUI; сайт не изменён")}));
 c.append(acts);
 if(n.description)c.append(E("p","",n.description));else if(isGroup)c.append(E("p","",sizeLabel(n)+" в пространстве. Пузырь объединяет объекты по назначению, а не изменяет их физическое расположение."));
 if(n.kind==="topic")c.append(E("p","","Тема присутствует в оглавлении. Отдельный адрес пока не найден; открывается исходный каталог, а не выдуманная страница."));
 if(url){const a=E("a","url",url);a.href=url;a.target="_blank";a.rel="noopener";c.append(a,E("p","",n.verified?"Страница обнаружена обходчиком.":"Адрес из опубликованных карт; текущий HTTP-статус не подтверждён."))}
 c.append(E("h3","","Смысловые категории"));const tags=E("div");if(n.tags.length)for(const t of n.tags){const b=E("button","tag",names[t]||t);b.onclick=()=>{closeSheet();if(node("x:"+t))navigate(["root","s:cross","x:"+t]);else toast("Категория без отдельного пространства")};tags.append(b)}else tags.append(E("p","","Категории пока не определены."));c.append(tags);
 if(isGroup){const list=E("div","related-list");for(const ch of n.children.slice(0,7)){const x=node(ch);if(!x)continue;const b=E("button","",x.title);b.append(E("small","",sizeLabel(x)));b.onclick=()=>openObject(ch,!x.vennChild);list.append(b)}if(list.childElementCount){c.append(E("h3","","Внутри"),list)}}
 const rel=related(n).slice(0,4);if(rel.length){c.append(E("h3","","Рядом по смыслу"),relationList(rel));const all=E("button","secondary","Все связи →");all.onclick=()=>showRelated(id);c.append(all)}}
function relationList(rows){const list=E("div","related-list");for(const {n,r} of rows){const b=E("button","",n.title);b.append(E("small","",(subjects[n.subject]?.title||"")+" · "+(r.type==="link"?"Ссылка сайта":"Предложенная связь: "+r.label)));b.title=r.why||r.label;b.onclick=()=>showObject(n.id);list.append(b)}return list}
function showRelated(id){const n=node(id);if(!n)return;menuId=id;const c=showSheet("Смысловые связи",n.title,pathFor(id));c.append(E("p","","Сплошные связи — обнаруженные гиперссылки. Пунктирные — предложения по общим понятиям, не доказанные зависимости."));const rows=related(n);if(rows.length)c.append(relationList(rows));else c.append(E("p","","Пока связи не обнаружены."));const b=E("button","secondary","← Свойства");b.onclick=()=>showObject(id);c.append(b)}
function exportContext(){const contexts=pins.map(p=>({...p,objects:leaves(p.id).map(n=>({title:n.title,url:n.url,source:n.source,topics:n.tags.map(t=>names[t])}))}));const o={schema:"sui.context.v1",generated:new Date().toISOString(),contexts};const a=E("a");const blob=URL.createObjectURL(new Blob([JSON.stringify(o,null,2)],{type:"application/json"}));a.href=blob;a.download="sui-context.json";a.click();setTimeout(()=>URL.revokeObjectURL(blob),1000);toast("Контекст экспортирован")}
function savePrefs(){storage.set("prefs",{motion:prefs.motion,links:prefs.links,select:false})}
function settings(){if(!loaded){toast("Каталог ещё загружается");return}const c=showSheet("SUI 0.4.1","Настройки пространства","Alterna · прототип");for(const [k,label] of [["motion","Мягкая анимация"],["links","Показывать связи"]]){const row=E("label","settings-item",label),cb=E("input");cb.type="checkbox";cb.checked=prefs[k];cb.onchange=()=>{prefs[k]=cb.checked;savePrefs();renderHeader();buildEdges()};row.append(cb);c.append(row)}
 c.append(E("h3","","Каталог"),E("p","",stats.urls+" URL из публичных источников, "+stats.topics+" тем без отдельных адресов. Проверено обходчиком: "+stats.verified+". "+(generated?.note||seed.note||"")),E("p","","Движок: "+(engine==="three"?"Three.js · WebGL":"резервный Canvas / CSS")+". Связи по смыслу построены по ключевым понятиям; это не embeddings и не редактор сайта."));
 const actions=E("div","actions");actions.append(action("Сброс вида","◎",()=>{closeSheet();home();resetCamera()}),action("Вернуть скрытые","↺",()=>{hidden.clear();storage.set("hidden",[]);closeSheet();buildScene(false);toast("Все объекты восстановлены")}),action("Экспорт контекста","↓",exportContext));c.append(actions);
 const input=E("input");input.type="file";input.accept=".json,application/json";input.hidden=true;input.onchange=async()=>{try{const f=input.files[0];if(!f)return;const g=JSON.parse(await f.text());if(!Array.isArray(g.rows)||!g.rows.every(r=>typeof r.title==="string"&&typeof r.url==="string"&&safeUrl(r.url)))throw Error("Некорректный каталог");generated=g;rebuild();history=["root"];closeSheet();buildScene();renderPins();toast("Импортировано "+g.rows.length+" записей")}catch(e){toast("Импорт не удался: "+e.message)}};const imp=E("button","secondary","Импортировать каталог JSON");imp.onclick=()=>input.click();c.append(imp,input);
 c.append(E("h3","","Управление"),E("p","","Тап — раскрытие. Удержание 0,52 с / правая кнопка — свойства. Тап по пустому фону — на уровень выше. Перетаскивание фона — панорама. Колесо и щипок — семантический зум. Выбор — сохранение нескольких путей. «Вместе» — общий контекст."));
 const src=E("a","url","Исходные карты Alterna ↗");src.href="https://alterna-edu.ru/done.html";src.target="_blank";src.rel="noopener";c.append(src)}
function showSearch(){if(!loaded)return;closeSheet();$("searchPanel").hidden=false;$("query").focus();search()}
function closeSearch(){$("searchPanel").hidden=true}
function search(){const q=norm($("query").value),rs=$("results");rs.replaceChildren();if(!q){rs.append(E("p","sheet-path","Ищите по названию, предмету или смыслу: свет, графы, энергия, язык, моделирование."));return}const terms=q.split(" ");const all=[...nodes.values()].filter(n=>n.id!=="root"&&n.id!=="context"&&!n.zone?.empty&&!n.vennChild&&!n.id.startsWith("venn:context:")&&!hidden.has(n.id)).map(n=>{const title=norm(n.title),hay=norm([n.title,n.description,n.theme,subjects[n.subject]?.title,...n.tags.map(t=>names[t])].join(" "));let score=0;for(const word of terms){if(title.includes(word))score+=8;else if(hay.includes(word))score+=2;else return {n,score:0}}if(title===q)score+=20;return {n,score}}).filter(x=>x.score).sort((a,b)=>b.score-a.score||a.n.title.localeCompare(b.n.title,"ru")).slice(0,30);
 if(!all.length)rs.append(E("p","sheet-path","Ничего не найдено."));for(const {n} of all){const b=E("button","result",n.title);b.append(E("small","",pathFor(n.id)+" · "+sizeLabel(n)));b.onclick=()=>{closeSearch();openObject(n.id,true)};rs.append(b)}}
function toast(msg){clearTimeout(toastTimer);$("toast").textContent=msg;$("toast").hidden=false;toastTimer=setTimeout(()=>$("toast").hidden=true,2600)}
$("home").onclick=home;$("overview").onclick=home;$("back").onclick=back;$("recenter").onclick=resetCamera;$("zoomIn").onclick=()=>zoomButton(1);$("zoomOut").onclick=()=>zoomButton(-1);$("prev").onclick=()=>{if(page>0){page--;resetCamera();buildScene()}};$("next").onclick=()=>{page++;resetCamera();buildScene()};
$("relationsBtn").onclick=()=>{prefs.links=!prefs.links;savePrefs();renderHeader();buildEdges();toast(prefs.links?"Связи: сплошные — ссылки, пунктир — смысл":"Связи скрыты")};
$("selectBtn").onclick=()=>{prefs.select=!prefs.select;renderHeader();toast(prefs.select?"Режим выбора: тап закрепляет контекст":"Режим погружения")};
$("compare").onclick=()=>{if(!pins.length)return;refreshContext();prefs.select=false;navigate(["root","context"]);};$("closeSheet").onclick=closeSheet;$("sheetBackdrop").onclick=closeSheet;$("settingsBtn").onclick=settings;$("searchBtn").onclick=showSearch;$("closeSearch").onclick=closeSearch;$("query").oninput=search;$("readerClose").onclick=closeReader;$("readerPin").onclick=()=>{if(readerId){pinId(readerId);$("readerPin").textContent=pins.some(p=>p.id===readerId)?"✓ Закреплено":"⊕ Закрепить"}};$("readerInfo").onclick=()=>{if(readerId)showObject(readerId)};
document.addEventListener("keydown",e=>{if(e.key==="Escape"){if(!$("sheet").hidden)closeSheet();else if(!$("searchPanel").hidden)closeSearch();else if(!$("reader").hidden)closeReader();else back()}else if(e.key==="/"&&!["INPUT","TEXTAREA"].includes(document.activeElement?.tagName)){e.preventDefault();showSearch()}});
new ResizeObserver(resize).observe(stage);window.addEventListener("resize",resize);window.addEventListener("pagehide",()=>{cancelAnimationFrame(animationFrame);stopLong()});window.addEventListener("pageshow",e=>{if(e.persisted&&loaded){cancelAnimationFrame(animationFrame);animationFrame=requestAnimationFrame(drawFrame);resize()}});
async function load(){prepareEdges();try{const response=await fetch("./catalog.seed.json");if(!response.ok)throw Error("seed "+response.status);seed=await response.json();try{const r=await fetch("./catalog.generated.json",{cache:"no-cache"});if(r.ok){const g=await r.json();if(Array.isArray(g.rows)&&g.rows.length)generated=g}}catch{}rebuild();resize();buildScene();renderPins();$("loader").hidden=true;initEngine();animationFrame=requestAnimationFrame(drawFrame)}catch(e){$("loader").hidden=false;$("loader").textContent="Каталог не загрузился. Откройте через GitHub Pages или запустите в каталоге проекта python -m http.server 8000. "+e.message;console.error(e)}}
load();
})();
