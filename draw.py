"""Generate the three-channel example used in the paper. ReportLab 4.4.9."""
from pathlib import Path
import os
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

roots = [Path(p) for p in (os.getenv('DEJAVU_DIR'), 'C:/Windows/Fonts',
         '/usr/share/fonts/truetype/dejavu', '/usr/local/share/fonts',
         '/Library/Fonts', Path.home() / 'Library/Fonts') if p]
for tag, name in [('regular','DejaVuSans'),('heavy','DejaVuSans-Bold'),('italics','DejaVuSerif-Italic')]:
    source = next((p/(name+'.ttf') for p in roots if (p/(name+'.ttf')).is_file()),None)
    if not source:
        raise FileNotFoundError(f'Please set DEJAVU_DIR to the directory containing {name}.ttf')
    pdfmetrics.registerFont(TTFont(tag,str(source)))

out = Path(os.environ.get("RATES_BUILD", "."))
out.mkdir(exist_ok=True,parents=True)
c = canvas.Canvas(str(out/"clock.pdf"),pagesize=(720,224),pageCompression=1,invariant=1)
ink,teal,rust,pale,cream,grey = "#152f36","#06645c","#953a24","#d9e5e2","#f6f7f4","#456064"

def text(x,y,s,face="regular",size=15,color=ink,align="left"):
    c.setFillColor(HexColor(color))
    c.setFont(face, size)
    if align == "left":
        c.drawString(x,224-y,s)
    else:
        c.drawCentredString(x,224-y,s)

c.setFillColor(HexColor(cream))
c.roundRect(0,0,720,224,8,fill=1,stroke=0)
text(19,28,"THREE SENSORS", "heavy",13,teal)
text(236,28,"CLOCK PHASE", "heavy",13,teal)
text(571,28,"RATE", "heavy",13,teal)
for j in range(9):
    x=222+38*j
    text(x,55,str(j%3),"heavy",15,grey,"c")
for i in [3,6]:
    x=203+38*i
    c.setStrokeColor(HexColor("#c6d6d3"))
    c.setLineWidth(1)
    c.line(x,224-42,x,224-174)
for i,(name,formula) in enumerate([("A","u"),("B","v"),("C","u + v")]):
    y=80+38*i
    text(22,y+6,name,"heavy",18,ink)
    text(56,y+6,formula,"italics",21,ink)
    text(573,y+5,"2 of 3","heavy",16,teal)
    for j in range(9):
        x=222+38*j
        active=(i-j)%3 in (0,1)
        c.setFillColor(HexColor((teal if i!=2 else rust) if active else pale))
        c.circle(x,224-y,11,fill=1,stroke=0)
        if active:
            c.setStrokeColor(HexColor("#ffffff"))
            c.setLineWidth(2)
            c.line(x-4,224-y,x-1,224-y-3)
            c.line(x-1,224-y-3,x+5,224-y+4)
text(20,207,"Read A and B, then B and C, then C and A. Every pair determines both unknowns.","regular",15,ink)
c.showPage()
c.save()
