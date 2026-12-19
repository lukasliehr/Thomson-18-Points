"""Build the manuscript from PROOF.md with vector mathematics and running heads."""
from pathlib import Path
import math,io,os,re,subprocess
import typst,pymupdf as fitz
from PIL import Image,ImageDraw
from reportlab.pdfgen import canvas
from reportlab.lib import colors
from pypdf import PdfReader,PdfWriter
def illustration(c):
    # Orthographic projection of the 18 charges and their 48 short contact arcs.
    from math import pi,sqrt,cos,sin
    from itertools import combinations
    shade=['#be592d','#0d7172','#254877']
    z=0.6751471684502996; q=0.203410424343165
    data=[((0,0,1),0),((0,0,-1),0)]
    for h,step,orbit in [(z,0,1),(q,1,2),(-q,0,2),(-z,1,1)]:
        r=sqrt(1-h*h)
        for k in range(4):
            phi=pi*(step+2*k)/4
            data.append(((r*cos(phi),r*sin(phi),h),orbit))
    az,el=.32,.29
    x0,y0,R=145,142,73
    def proj(u):
        a,b,d=u
        x=a*cos(az)-b*sin(az);y=a*sin(az)+b*cos(az)
        return x0+R*x,y0+R*(d*cos(el)-y*sin(el)),y*cos(el)+d*sin(el)
    def norm(u):
        r=sqrt(sum(t*t for t in u))
        return [t/r for t in u]
    c.setLineCap(1);c.setStrokeColor(colors.HexColor('#b2cbd0'))
    c.setLineWidth(.7);c.setFillColor(colors.HexColor('#f6fafb'));c.circle(x0,y0,R,fill=1)
    edges=[]
    for (p,_),(r,_) in combinations(data,2):
        if sum(a*b for a,b in zip(p,r))<.37:continue
        arcs=[proj(norm([a*i+b*(28-i) for a,b in zip(p,r)])) for i in range(29)]
        edges.append(arcs)
    assert len(edges)==48
    for p,o in data:
        assert sum(sum(x*y for x,y in zip(p,r))>=.37 for r,_ in data)-1==[4,6,5][o]
    for side in (-1,1):
        c.setStrokeColor(colors.HexColor('#bdcfd5' if side<0 else '#486d83'))
        c.setLineWidth(.46 if side<0 else .9)
        for arc in edges:
            path=c.beginPath();on=False
            for x,y,d in arc:
                if d*side<0:on=False;continue
                if on:path.lineTo(x,y)
                else:path.moveTo(x,y)
                on=True
            c.drawPath(path)
        for point,orbit in data:
            x,y,d=proj(point)
            if d*side<0:continue
            co=colors.HexColor(shade[orbit])
            c.setFillColor(co if side>0 else colors.linearlyInterpolatedColor(co,colors.white,0,1,.48))
            c.setLineWidth(.7);c.setStrokeColor(colors.white)
            c.circle(x,y,3.8 if side>0 else 3.2,fill=1)
    c.setFillColor(colors.HexColor('#133850'));c.setFont('Helvetica-Bold',11.5)
    c.drawString(253,195,'Three vertex orbits')
    c.setFont('Helvetica',9);c.setFillColor(colors.HexColor('#446579'))
    c.drawString(253,179,'Contact graph at product threshold 0.37')
    for j,(count,name,deg) in enumerate([(2,'Poles',4),(8,'Outer squares',6),(8,'Inner squares',5)]):
        y=156-j*21
        c.setFillColor(colors.HexColor(shade[j]));c.circle(258,y+3,3.6,fill=1,stroke=0)
        c.setFillColor(colors.HexColor('#223c4c'));c.setFont('Helvetica',9.4)
        c.drawString(270,y,name);c.drawString(373,y,f'{count} vertices');c.drawString(455,y,f'Degree {deg}')
    c.setFont('Helvetica-Oblique',8.5);c.setFillColor(colors.HexColor('#446579'))
    c.drawString(253,88,'Lighter arcs and points are on the far side.')

root=Path.cwd()
src=(root/'PROOF.md').read_text()
# Restore Pandoc math from the delimiters needed for GitHub Markdown.
src=src.replace('\n```math\n','$$\n').replace('\n```\n','\n$$')
src=src.replace('$`','$').replace('`$','$')
src=src.replace(r'\lt ','<').replace(r'\gt ','>').replace(r'\\[2pt]',r'\\')
pandoc=os.getenv('PANDOC','pandoc')
src=src.replace('<!-- NEW_PAGE -->','ZZZNEWPAGEZZZ')
r=subprocess.run([pandoc,'-f','markdown','-t','typst','--wrap=none'],input=src,text=True,capture_output=True,check=True)
if r.stderr:print(r.stderr)
assert '[WARNING]' not in r.stderr
pages=r.stdout.split('ZZZNEWPAGEZZZ')
pref=r'''#set document(title: "The Thomson problem for eighteen points")
#set page(paper:"a4",margin:(x:20mm,top:21mm,bottom:21mm))
#set text(size:10.7pt,font:"Libertinus Serif",lang:"en",fill:rgb("#172331"))
#set par(justify:true,leading:0.63em,spacing:1.04em)
#set math.equation(numbering:none)
#show math.equation.where(block:true): set block(above:0.95em,below:0.95em)
#show heading.where(level:1): set text(size:16pt,weight:"bold",fill:rgb("#113550"))
#show heading.where(level:1): set block(above:1em,below:0.85em)
#show heading.where(level:2): set text(size:12.3pt,weight:"bold",fill:rgb("#0c6667"))
#show heading.where(level:2): set block(above:1.04em,below:0.64em)
#show link: set text(fill:rgb("#006a77"))
#show raw: set text(size:0.86em,fill:rgb("#105363"))
#show table: set text(size:0.90em)
#set table(inset: (x: 4pt, y: 4pt), stroke:(x: none,y:0.45pt+rgb("#b4c9cf")),fill: (x,y)=>if y==0 {rgb("#dcebee")} else if calc.odd(y){rgb("#f3f7f8")}else{white})
#show table.cell.where(y:0): set text(weight:"bold",fill:rgb("#113550"))
#set figure(gap:0.2em)
'''
def typeset(p,size,i):
    p=p.strip()
    if i==1:p='#set par(leading:0.58em,spacing:0.96em)\n'+p
    if i==23:p='#show raw.where(block:true): set text(size:1.13em)\n'+p
    p=p.replace('table.hline(),','')
    p=re.sub(r'^<[^>]+>\n','',p,flags=re.M)
    if i==1:p=p.replace('= The Thomson problem for eighteen points','#text(size:21pt,weight:"bold",fill:rgb("#113550"))[The Thomson problem for eighteen points]\n')
    sizes={5:'(8%, 29%, 33%, 30%)',14:'(17%, 10%, 12%, 13%, 15%, 17%, 16%)',15:'(69%, 31%)',17:'(46%, 16%, 16%, 22%)',19:'(52%, 48%)',24:'(16%, 41%, 43%)'}
    if i in sizes:p=re.sub(r'columns: \([^)]+\)', 'columns: '+sizes[i],p)
    return '#set text(size:%.2fpt)\n'%size+p+'\n'
def convert(t):
    (root/'main.typ').write_text(t)
    return typst.compile('main.typ')
parts=[]
for i,p in enumerate(pages,1):
    for sz in [11.1,10.9,10.7,10.5,10.3,10.1,9.9,9.7,9.5,9.3]:
        sec=typeset(p,sz,i)
        doc=fitz.open(stream=convert(pref+sec),filetype='pdf')
        boxes=[b for b in doc[0].get_text('blocks') if b[4].strip()]
        if len(doc)==1 and max(b[2] for b in boxes)<547 and min(b[0] for b in boxes)>48 and (i!=1 or max(b[3] for b in boxes)<609):break
    print(i,sz,len(doc),*(round(z) for z in [min(b[0] for b in boxes),max(b[2] for b in boxes),max(b[3] for b in boxes)]),flush=True)
    parts.append(sec)
doc=convert(pref+'\n#pagebreak()\n'.join(parts))
(root/'body.pdf').write_bytes(doc)
reader=PdfReader(io.BytesIO(doc))
n=len(reader.pages);writer=PdfWriter()
buf=io.BytesIO()
c=canvas.Canvas(buf,pagesize=(595.276,841.89),invariant=True)
for i,page in enumerate(reader.pages,1):
    w=float(page.mediabox.width);h=float(page.mediabox.height)
    c.setPageSize((w,h))
    c.setLineWidth(0.55);c.setStrokeColor(colors.HexColor('#b1c8cc'))
    c.line(56.7,h-43,w-56.7,h-43);c.line(56.7,43,w-56.7,43)
    c.setStrokeColor(colors.HexColor('#137679'));c.setLineWidth(1.7)
    c.line(56.7,h-43,87,h-43)
    c.setFillColor(colors.HexColor('#123d53'));c.setFont('Helvetica-Bold',8.4)
    c.drawString(56.7,h-35,'THOMSON PROBLEM     /     18 POINTS')
    c.setFillColor(colors.HexColor('#227175'));c.setFont('Helvetica',8.4)
    c.drawRightString(w-56.7,h-35,'Computer-assisted proof')
    c.setFillColor(colors.HexColor('#416075'));c.setFont('Helvetica',8.1)
    c.drawString(56.7,29,'Global optimality and uniqueness')
    c.drawRightString(w-56.7,29,f'{i:02}   /   {n:02}')
    if i==1:illustration(c)
    c.showPage()
c.save();buf.seek(0)
overlay=PdfReader(buf)
for i,page in enumerate(reader.pages):
    page=writer.add_page(page)
    page.merge_page(overlay.pages[i])
    page.compress_content_streams()
writer.add_metadata({'/Title':'The Thomson problem for eighteen points','/Subject':'A computer-assisted proof of global optimality and uniqueness'})
if n==len(parts):
    for i,p in enumerate(pages):
        title=p.strip().splitlines()[0].lstrip('= ')
        writer.add_outline_item(title=title,page_number=i)
writer.write('Thomson18.pdf')
pdf=fitz.open('Thomson18.pdf')
print('PDF',len(pdf),'pages expected',len(parts))
for idx in range(0,n,8):
    sheet=Image.new('RGB',(4*349,2*496),'#d0dbdc')
    for j in range(8):
        if j+idx>=n:break
        page=pdf[j+idx]
        pix=page.get_pixmap(matrix=fitz.Matrix(.575,.575))
        im=Image.frombytes("RGB",(pix.width,pix.height),pix.samples)
        sheet.paste(im,((j%4)*349+3,(j//4)*496+4))
        if j+idx+1 in [1,4,5,6,11,15,18,22,23,24]:
            page.get_pixmap(matrix=fitz.Matrix(1.2,1.2)).save(f'page{j+idx+1}.png')
    sheet.save('sheet%d.png'%idx)
