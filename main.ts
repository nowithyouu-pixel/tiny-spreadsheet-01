import{mkdirSync as K,readdirSync as J,readFileSync as R,writeFileSync as S}from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const E=c=>({e:c}),V=E('#VALUE!'),D=E('#DIV/0!'),Q=E('#REF!'),M=E('#NAME?'),A=E('#N/A'),U=E('#NUM!'),Y=E('#CIRC!');
const e=v=>v?.e!==undefined;
const fi=x=>Number.isFinite(x)?x:U;
const D0=Date.UTC(1899,11,30);
const NT=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
let G;
const tn=v=>typeof v=='number'?v:v===null?0:e(v)?v:typeof v=='boolean'?+v:(G=NT.exec(v))==null?V:+G[1]/(G[2]?100:1);
const tt=v=>typeof v=='string'?v:v===null?'':e(v)?v:typeof v=='boolean'?(v?'TRUE':'FALSE'):''+ +v.toPrecision(15);
const tb=v=>typeof v=='boolean'?v:e(v)?v:v===null?false:typeof v=='number'?v!==0:(v=v.toUpperCase())=='TRUE'?true:v=='FALSE'?false:V;
const rk=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const zz=v=>typeof v=='number'?0:typeof v=='string'?'':false;
const od=(a,b)=>{
if(a===null&&b===null)return 0;
if(a===null)a=zz(b);else if(b===null)b=zz(a);
const x=rk(a),y=rk(b);
if(x!==y)return x<y?-1:1;
if(x==1){a=a.toLowerCase();b=b.toLowerCase()}
return a<b?-1:a>b?1:0;
};
const TK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const cl=s=>[s.charCodeAt(0)-64,+s.slice(1)];
function P(s){
const t=[];
let m;
TK.lastIndex=0;
while((m=TK.exec(s))!==null)t.push(m);
let i=0;
const op=v=>t[i]&&t[i][5]===v;
const bn=(n,o)=>()=>{let a=n();while(t[i]&&o.includes(t[i][5]))a=['b',t[i++][5],a,n()];return a};
const pr=()=>{
const x=t[i++];
if(!x)return['w',''];
if(x[1]!=null)return['l',+x[1]];
if(x[2]!=null)return['l',x[2].slice(1,-1).replaceAll('""','"')];
if(x[3]!=null){
const[p,q]=x[3].replaceAll('$','').split(':'),a=cl(p);
if(q===undefined)return['r',a[0],a[1]];
const b=cl(q);
return['g',Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])];
}
if(x[4]!=null){
const w=x[4].toUpperCase();
if(op('(')){
i++;
const a=[];
if(!op(')')){a.push(cm());while(op(',')){i++;a.push(cm())}}
if(op(')'))i++;
return['f',w,a];
}
if(w=='TRUE'||w=='FALSE')return['l',w=='TRUE'];
return['w',w];
}
if(x[5]=='('){
const v=cm();
if(op(')'))i++;
return v;
}
return['w',''];
};
const un=()=>op('-')||op('+')?['u',t[i++][5],un()]:pr();
const pc=()=>{let a=un();while(op('%')){i++;a=['p',a]}return a};
const pw=bn(pc,['^']),pd=bn(pw,['*','/']),sm=bn(pd,['+','-']),ct=bn(sm,['&']),cm=bn(ct,['=','<>','<','>','<=','>=']);
return cm();
}
function W(s){
const C=new Map(),Rs=[];
for(const L of s.split('\n')){
if(!L)continue;
const[c,v]=L.split('\t'),x={c:c.charCodeAt(0)-64,r:+c.slice(1)};
if(v[0]=='='){x.a=P(v.slice(1));Rs.push([c,x.c,x.r])}else x.v=v[0]=="'"?v.slice(1):v=='TRUE'?true:v=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(v)?+v:v;
C.set(x.r*32+x.c,x);
}
const Fm=[...C.values()].filter(x=>x.a),Dp=new Map();
for(const f of Fm){
const q=[];
const w=n=>{
if(n[0]=='r')q.push([n[1],n[2],n[1],n[2]]);
else if(n[0]=='g')q.push(n.slice(1));
else if(n[0]=='b'){w(n[2]);w(n[3])}
else if(n[0]=='u')w(n[2]);
else if(n[0]=='p')w(n[1]);
else if(n[0]=='f')for(const a of n[2])w(a);
};
w(f.a);
const o=new Set();
for(const n of q)for(const g of Fm)if(g.c>=n[0]&&g.c<=n[2]&&g.r>=n[1]&&g.r<=n[3])o.add(g);
Dp.set(f,[...o]);
}
const Ci=new Set();
const rr=(w,f,s)=>Dp.get(w).some(u=>u===f||!s.has(u)&&s.add(u)&&rr(u,f,s));
for(const f of Fm){const s=new Set([f]);if(rr(f,f,s))Ci.add(f)}
const g=(c,r)=>{
const x=C.get(r*32+c);
if(!x)return null;
if(!x.a)return x.v;
if(Ci.has(x))return Y;
if(x.v===undefined){const v=ev(x.a);x.v=v===null?0:v}
return x.v;
};
const rc=n=>n[0]=='g'?n:n[0]=='r'?['g',n[1],n[2],n[1],n[2]]:null;
const cs=q=>{
const o=[];
for(let r=q[2];r<=q[4];r++)for(let c=q[1];c<=q[3];c++)o.push(g(c,r));
return o;
};
const ns=a=>{
const o=[];
for(const n of a){
const q=rc(n);
if(q){for(const v of cs(q)){if(e(v))return v;if(typeof v=='number')o.push(v)}}
else{const v=tn(ev(n));if(e(v))return v;o.push(v)}
}
return o;
};
const lk=(v,l,t)=>{
let f=-1;
for(let k=0;k<l.length;k++){
const x=l[k];
if(x===null||v===null||e(x)||e(v)||rk(x)!=rk(v))continue;
const o=od(x,v);
if(t==0){if(o==0)return k}
else if(t==1?o<=0:o>=0)f=k;
else break;
}
return f;
};
const ct=(a,l,h)=>a.length>=l&&a.length<=h;
const wt=a=>{const v=tn(ev(a));return e(v)?v:Math.trunc(v)};
const sd=(a,l)=>{
if(!ct(a,1,2))return V;
const t=tt(ev(a[0]));
if(e(t))return t;
const n=a.length==2?wt(a[1]):1;
if(e(n))return n;
if(n<0)return V;
return l?t.slice(0,n):n==0?'':t.slice(-n);
};
const pt=(a,k)=>{
if(!ct(a,1,1))return V;
let n=tn(ev(a[0]));
if(e(n))return n;
n=Math.floor(n);
if(n<61||n>2958465)return U;
const d=new Date(D0+n*864e5);
return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][k];
};
const FN={
__proto__:null,
SUM:a=>{const s=ns(a);return e(s)?s:fi(s.reduce((x,y)=>x+y,0))},
AVERAGE:a=>{const s=ns(a);return e(s)?s:s.length?fi(s.reduce((x,y)=>x+y,0)/s.length):D},
MIN:a=>{const s=ns(a);return e(s)?s:s.length?Math.min(...s):0},
MAX:a=>{const s=ns(a);return e(s)?s:s.length?Math.max(...s):0},
COUNT:a=>{
let n=0;
for(const x of a){
const q=rc(x);
if(q){for(const v of cs(q))if(typeof v=='number')n++;continue}
const v=ev(x);
if(typeof v=='number')n++;
else if(typeof v=='boolean'||(typeof v=='string'&&!e(tn(v))))n++;
}
return n;
},
IF:a=>{
if(!ct(a,2,3))return V;
const c=tb(ev(a[0]));
if(e(c))return c;
if(c)return ev(a[1]);
return a.length==3?ev(a[2]):false;
},
VLOOKUP:a=>{
if(!ct(a,3,4))return V;
const v=ev(a[0]);
if(e(v))return v;
if(v===null)return A;
const q=rc(a[1]);
if(!q)return V;
const c=wt(a[2]);
if(e(c))return c;
const p=a.length==4?tb(ev(a[3])):true;
if(e(p))return p;
if(c<1)return V;
if(c>q[3]-q[1]+1)return Q;
const k=lk(v,cs(['g',q[1],q[2],q[1],q[4]]),p?1:0);
if(k<0)return A;
return g(q[1]+c-1,q[2]+k);
},
INDEX:a=>{
if(!ct(a,2,3))return V;
const q=rc(a[0]);
if(!q)return V;
let r=wt(a[1]);
if(e(r))return r;
let c=1;
if(a.length==3){c=wt(a[2]);if(e(c))return c}
else if(q[2]==q[4]&&q[3]>q[1]){c=r;r=1}
if(r<1||c<1)return V;
if(r>q[4]-q[2]+1||c>q[3]-q[1]+1)return Q;
return g(q[1]+c-1,q[2]+r-1);
},
MATCH:a=>{
if(!ct(a,2,3))return V;
const v=ev(a[0]);
if(e(v))return v;
if(v===null)return A;
const q=rc(a[1]);
if(!q)return V;
let t=1;
if(a.length==3){t=wt(a[2]);if(e(t))return t;t=Math.sign(t)}
if(q[2]!=q[4]&&q[1]!=q[3])return A;
const k=lk(v,cs(q),t);
return k<0?A:k+1;
},
CONCAT:a=>{
let s='';
for(const x of a){
const q=rc(x);
for(const v of q?cs(q):[ev(x)]){
const t=tt(v);
if(e(t))return t;
s+=t;
}
}
return s;
},
LEFT:a=>sd(a,true),
RIGHT:a=>sd(a,false),
LEN:a=>{
if(!ct(a,1,1))return V;
const t=tt(ev(a[0]));
return e(t)?t:t.length;
},
DATE:a=>{
if(!ct(a,3,3))return V;
const p=[];
for(const x of a){const v=wt(x);if(e(v))return v;p.push(v)}
if(p[0]<1900||p[0]>9999)return U;
const s=(new Date(Date.UTC(p[0],p[1]-1,1)).setUTCDate(p[2])-D0)/864e5;
return s>=61&&s<=2958465?s:U;
},
YEAR:a=>pt(a,0),
MONTH:a=>pt(a,1),
DAY:a=>pt(a,2)
};
function bn(o,a,b){
if(o=='&'){
const s=tt(a);
if(e(s))return s;
const t=tt(b);
return e(t)?t:s+t;
}
if(o=='='||o=='<>'||o=='<'||o=='>'||o=='<='||o=='>='){
if(e(a))return a;
if(e(b))return b;
const r=od(a,b);
return o=='='?r==0:o=='<>'?r!=0:o=='<'?r<0:o=='>'?r>0:o=='<='?r<=0:r>=0;
}
const x=tn(a);
if(e(x))return x;
const y=tn(b);
if(e(y))return y;
if(o=='+'||o=='-'||o=='*'||o=='/')return o=='/'?(y==0?D:fi(x/y)):fi(o=='+'?x+y:o=='-'?x-y:x*y);
if(x==0&&y==0)return U;
if(x==0&&y<0)return D;
const p=Math.pow(x,y);
return Number.isNaN(p)?U:fi(p);
}
const H={
l:n=>n[1],
r:n=>g(n[1],n[2]),
g:()=>V,
w:()=>M,
u:n=>{const v=ev(n[2]);if(n[1]=='+')return v;const x=tn(v);return e(x)?x:x==0?0:-x},
p:n=>{const x=tn(ev(n[1]));return e(x)?x:x/100},
f:n=>{const f=FN[n[1]];return f?f(n[2]):M},
b:n=>bn(n[1],ev(n[2]),ev(n[3]))
};
function ev(n){return H[n[0]](n)}
const fm=v=>e(v)?v.e:typeof v=='boolean'?(v?'TRUE':'FALSE'):typeof v=='string'?JSON.stringify(v):v===null?'0':''+(v==0?0:v);
return Rs.map(z=>z[0]+'\t'+fm(g(z[1],z[2]))+'\n').join('');
}
for(const d of J(I).sort()){
K(O+'/'+d,{recursive:true});
S(O+'/'+d+'/values.txt',W(R(I+'/'+d+'/workbook.txt','utf8')));
}
