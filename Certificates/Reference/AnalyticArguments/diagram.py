"""Draw the graph and longitude pattern in the README. No proof step uses this drawing."""
from pathlib import Path
from math import sin, cos, pi, sqrt
from itertools import combinations
import json

HERE = Path(__file__).resolve().parent
graph = json.loads((HERE.parent/'Certificates/N18/graph.json').read_text())
A, B = 0.6751471684502996, 0.2034104243431650
navy, teal, amber = '#254c82', '#008075', '#be591f'
ink, sub, edge = '#173852', '#476179', '#476984'
svg = ['''<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="368" viewBox="0 0 1000 368">
<title>Thomson minimizer for eighteen points</title>
<desc>On the left is the spherical contact graph. On the right the four rows of longitude positions alternate by 45 degrees from ring to ring. There are also two poles.</desc>
<rect width="1000" height="368" rx="14" fill="#f8fbfd"/>
<g font-family="DejaVu Sans, Arial, sans-serif">''']

def text(x,y,value,size=15,anchor="start",color=ink,bold=False):
    weight = 700 if bold else 400
    svg.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" fill="{color}" font-size="{size}" font-weight="{weight}">{value}</text>')

def dot(x,y,r,fill):
    svg.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{fill}" stroke="white" stroke-width="1.25"/>')

def project(u):
    a,b,d = u
    az,el = 0.32,0.29
    x,y = a*cos(az)-b*sin(az),a*sin(az)+b*cos(az)
    return 183+134*x,172-134*(d*cos(el)-y*sin(el)),y*cos(el)+d*sin(el)

def unit(u):
    norm = sqrt(sum(x*x for x in u))
    return [x/norm for x in u]

points = {i:((0,0,z),amber) for i,z in zip(graph['poles'],(1,-1))}
for ring,h,phase in zip(graph['rings'],(A,B,-B,-A),graph['phase_pi_over_q']):
    r = sqrt(1-h*h)
    for j,i in enumerate(ring):
        phi = pi*(phase+2*j)/4
        points[i] = ((r*cos(phi),r*sin(phi),h),teal if abs(h)==A else navy)

edges = []
for i,j in combinations(range(18),2):
    p,q = points[i][0],points[j][0]
    assert (sum(x*y for x,y in zip(p,q))>=0.37) == bool(graph['adjacency'][i][j])
    if graph['adjacency'][i][j]:
        edges.append([project(unit([x*k+y*(60-k) for x,y in zip(p,q)])) for k in range(61)])
assert len(edges)==48

svg.append('<circle cx="183" cy="172" r="134" fill="white" stroke="#adbfcd" stroke-width="1.5"/>')
for side in (-1,1):
    for arc in edges:
        path = ' '.join(f'{x:.2f},{y:.2f}' for x,y,z in arc if z*side>=0)
        if path:
            width,color = (2,edge) if side>0 else (1.3,'#c7d7e2')
            svg.append(f'<polyline points="{path}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round"/>')
    for p,color in points.values():
        x,y,z = project(p)
        if z*side>=0:
            dot(x,y,7 if side>0 else 6,color if side>0 else {navy:'#8caace',amber:'#e8a580',teal:'#72bfb8'}[color])
text(183,342,'48 edges and 32 triangular faces',15,'middle',sub)
svg.append('<path d="M365 33V335" stroke="#d3dfe7"/>')
text(402,47,'Four staggered squares',22,color=ink,bold=True)
text(402,75,'Each row gives the longitudes at one height.',15,color=sub)
for j in range(8):
    x=497+62*j
    svg.append(f'<path d="M{x} 107V264" stroke="#dbe6ed" stroke-dasharray="3,4"/>')
    text(x,288,f'{j*45}°',14,'middle',sub)
for j,label in enumerate(('+A','+B','−B','−A')):
    y = 124+42*j
    color = teal if j in (0,3) else navy
    text(449,y+6,label,18,'end',color,True)
    svg.append(f'<path d="M470 {y}H962" stroke="#c1d3df"/>')
    for k in range(j%2,8,2):
        dot(497+62*k,y,8,color)
for x,name,color in [(410,'2 poles',amber),(543,'8 points at ±A',teal),(758,'8 points at ±B',navy)]:
    dot(x,331,7,color)
    text(x+16,336,name,15,color=ink)
svg.append('</g></svg>')
(HERE/'configuration.svg').write_text('\n'.join(svg)+'\n')
