"""Generate the two paper figures with Python 3 and ReportLab.

Run python make_figures.py [path/to/last.json]. The table from last.cjs
may be stored alongside the script or under ../replication or ../data.
If available, Arial or Liberation Sans is used and subset-embedded in PDF.
"""
from __future__ import annotations

import json
import math
import os
import sys
from html import escape
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parent
WIDTH, HEIGHT = 446.4, 150.
LEFT, RIGHT, TOP, BOTTOM = 45.5, 432., 9., 117.
INK, DARK, TEAL = '#162433', '#233E5A', '#006C70'
GRID, RULE, LIGHT = '#D7DEE3', '#627383', '#83919B'

def choose_fonts():
    choices = [
        (Path(os.environ.get('WINDIR','C:/Windows'))/'Fonts', 'arial.ttf', 'arialbd.ttf'),
        (Path('/System/Library/Fonts/Supplemental'), 'Arial.ttf', 'Arial Bold.ttf'),
    ]
    for folder in ['liberation2','liberation']:
        choices.append((Path('/usr/share/fonts/truetype')/folder,
                        'LiberationSans-Regular.ttf','LiberationSans-Bold.ttf'))
    choices.append((Path('/usr/share/fonts/truetype/dejavu'),'DejaVuSans.ttf','DejaVuSans-Bold.ttf'))
    for folder,regular,bold in choices:
        if all((folder/f).is_file() for f in [regular,bold]):
            for name,f in [('Regular',regular),('Bold',bold)]:
                pdfmetrics.registerFont(TTFont(name,str(folder/f)))
            return
    raise RuntimeError('Please install Arial, Liberation Sans, or DejaVu Sans.')

def read_last():
    if len(sys.argv)>1:
        candidates=[Path(sys.argv[1])]
    else:
        candidates=[folder/'last.json' for folder in
                    (ROOT, ROOT.parent, ROOT.parent/'replication',ROOT.parent/'data',
                     ROOT.parent/'supplement')]
    source=next((p for p in candidates if p.exists()),None)
    if not source: raise FileNotFoundError('Supply the path to last.json.')
    return next(x for x in json.loads(source.read_text(encoding='utf-8-sig'))['small']
                if x['n']==100)

class Figure:
    """Draw matched PDF and SVG paths using a top-down point grid."""
    def __init__(self,stem,title,description):
        self.stem=stem
        self.pdf=Canvas(str(ROOT/(stem+'.pdf')),pagesize=(WIDTH,HEIGHT),
                        invariant=1,initialFontName='Regular',initialFontSize=9)
        self.pdf.setTitle(title)
        self.pdf.setAuthor('')
        self.pdf.setSubject(description)
        self.svg=[f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}pt" height="{HEIGHT}pt" viewBox="0 0 {WIDTH} {HEIGHT}" role="img">',
                  f'<title>{escape(title)}</title><desc>{escape(description)}</desc>',
                  '<g font-family="Arial,Liberation Sans,DejaVu Sans,sans-serif">']

    def line(self,points,color,width=.55,dash=None):
        pdf=self.pdf
        pdf.setLineJoin(1)
        pdf.setLineCap(0)
        pdf.setLineWidth(width)
        pdf.setDash(dash or [])
        pdf.setStrokeColor(HexColor(color))
        path=pdf.beginPath()
        path.moveTo(points[0][0],HEIGHT-points[0][1])
        for x,y in points[1:]:
            path.lineTo(x,HEIGHT-y)
        pdf.drawPath(path,stroke=1,fill=0)
        pts=' '.join(f'{x:.4f},{y:.4f}' for x,y in points)
        attr=' stroke-dasharray="'+' '.join(str(d) for d in dash)+'"' if dash else ''
        self.svg.append(f'<polyline points="{pts}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round"{attr}/>')

    def dot(self,x,y,color,r=2.55,stroke='#FFFFFF',border=.8):
        self.pdf.setDash([])
        self.pdf.setStrokeColor(HexColor(stroke))
        self.pdf.setFillColor(HexColor(color))
        self.pdf.setLineWidth(border)
        self.pdf.circle(x,HEIGHT-y,r,stroke=1,fill=1)
        self.svg.append(f'<circle cx="{x:.4f}" cy="{y:.4f}" r="{r}" fill="{color}" stroke="{stroke}" stroke-width="{border}"/>')

    def label(self,x,y,value,*,anchor='middle',size=9,color=INK,bold=False,rotate=False):
        font='Bold' if bold else 'Regular'
        pdf=self.pdf
        pdf.saveState()
        pdf.setFont(font,size)
        pdf.setFillColor(HexColor(color))
        pdf.translate(x,HEIGHT-y)
        if rotate: pdf.rotate(90)
        {'start':pdf.drawString,'middle':pdf.drawCentredString,'end':pdf.drawRightString}[anchor](0,0,value)
        pdf.restoreState()
        self.svg.append(f'<text transform="translate({x:.4f} {y:.4f}) rotate({-90 if rotate else 0})" font-size="{size}" font-weight="{700 if bold else 400}" text-anchor="{anchor}" fill="{color}">{escape(value)}</text>')

    def axes(self,X,Y,xlabel,ylabel,xticks,yticks):
        for yy,txt in yticks:
            y=Y(yy)
            if abs(y-BOTTOM)>0.01 and yy not in (.25,.75):
                self.line([(LEFT,y),(RIGHT,y)],GRID,.5)
            self.line([(LEFT-3,y),(LEFT,y)],RULE,.6)
            self.label(LEFT-5.5,y+3,txt,anchor='end',size=8.8)
        for xx,txt in xticks:
            x=X(xx)
            self.line([(x,BOTTOM),(x,BOTTOM+3)],RULE,.6)
            if txt: self.label(x,BOTTOM+13,txt,size=8.8)
        self.line([(LEFT,TOP),(LEFT,BOTTOM),(RIGHT,BOTTOM)],RULE,.65)
        self.label(10.3,(TOP+BOTTOM)/2,ylabel,size=9.4,rotate=True)
        self.label((LEFT+RIGHT)/2,145,xlabel,size=9.5)

    def finish(self):
        self.pdf.showPage()
        self.pdf.save()
        (ROOT/(self.stem+'.svg')).write_text('\n'.join(self.svg+['</g></svg>'])+'\n',encoding='utf-8')

def horizon():
    f=Figure('horizon','Asymptotic cost under polynomial horizons',
             'The limiting coefficient of (e minus 1) n log n equals one up to exponent one half, decreases linearly to zero at one, then remains zero.')
    X=lambda x:LEFT+(RIGHT-LEFT)*x/1.25
    Y=lambda y:BOTTOM-(BOTTOM-TOP)*y/1.06
    f.axes(X,Y,'Horizon exponent α','Limiting coefficient',
           [(0,'0'),(.25,'0.25'),(.5,'0.50'),(.75,'0.75'),(1,'1.00'),(1.25,'1.25')],
           [(0,'0'),(.25,'0.25'),(.5,'0.50'),(.75,'0.75'),(1,'1.00')])
    for x in [.5,1]:
        f.line([(X(x),Y(1)),(X(x),BOTTOM)],LIGHT,.75,[2.3,2.2])
    f.line([(X(0),Y(1)),(X(.5),Y(1)),(X(1),Y(0)),(X(1.25),Y(0))],TEAL,1.95)
    for x,y in [(.5,1),(1,0)]:
        f.dot(X(x),Y(y),DARK,3.1)
    f.label(X(.5)-9,38,'Last-state switch',anchor='end',bold=True,color=DARK)
    f.label(X(.5)-9,50,'H of order √n',anchor='end')
    f.label(X(.77),47,'2(1 − α)',color=TEAL,bold=True,size=9.6)
    f.label(X(1)+8,82,'Linear cost',anchor='start',color=DARK,bold=True)
    f.label(X(1)+8,94,'H of order n',anchor='start')
    f.finish()

def last_state(data):
    f=Figure('last-state','Last-state discounted returns on 100-bit OneMax',
             'Action 1 gives higher discounted return at 0.990. The curves cross near 0.993785, and action 8 has the higher return at 0.995.')
    lo,hi=.985,.9975
    X=lambda x:LEFT+(RIGHT-LEFT)*(x-lo)/(hi-lo)
    Y=lambda y:BOTTOM-(BOTTOM-TOP)*(y+127.5)/93.5
    f.axes(X,Y,'Discount factor γ','Discounted return',
           [(i/10000,f'{i/10000:.4f}') for i in range(9850,9976,25)],
           [(-x,'−'+str(x)) for x in (40,60,80,100,120)])
    pars={a['m']:(a['s'],a['c']) for a in data['actions']}
    def v(m,gamma):
        s,c=pars[m]
        return (s-c)/(1-gamma+gamma*s)
    cross=data['gammaLast']
    assert data['first']==8 and math.isclose(v(1,cross),v(8,cross),abs_tol=1e-10)
    assert v(1,.990)>v(8,.990) and v(1,.995)<v(8,.995)
    f.line([(X(cross),17),(X(cross),BOTTOM)],RULE,.7,[2,2])
    f.label(X(cross),11.45,f'γ ≈ {cross:.6f}',size=9.2,bold=True)
    for m,color,dash,dy in [(8,TEAL,[5.2,2.65],13),(1,DARK,None,-13)]:
        xvals=[lo+(hi-lo)*i/520 for i in range(521)]
        f.line([(X(x),Y(v(m,x))) for x in xvals],color,1.7,dash)
        for x in (.990,.995):
            f.dot(X(x),Y(v(m,x)),color,r=2.8)
        f.label(LEFT+7,11.45 if m==1 else Y(v(m,lo))+dy,'m = '+str(m),anchor='start',size=9.6,color=color,bold=True)
    f.dot(X(cross),Y(v(1,cross)),'#FFFFFF',r=2.65,stroke=INK,border=1.15)
    f.finish()

if __name__=='__main__':
    choose_fonts()
    horizon()
    last_state(read_last())

