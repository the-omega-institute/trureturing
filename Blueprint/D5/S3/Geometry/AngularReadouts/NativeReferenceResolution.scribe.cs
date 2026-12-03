using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class NativeReferenceResolutionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which line separations can two labelled reference probabilities hide at a given accuracy?",
        H("Line resolution from two native reference squares"),
        Blocks(
            Paragraph(Text("Prepare the unit transverse body reference j and write its laboratory coordinates as (c,d). The pure native row (0,0,1,0) reads U=c². The native row (1,1,1,1)/2 reads V=(c+d)²/4. Reversing the reference has no effect. For two unit references let s be the absolute determinant of their two coordinate vectors, the sine of the angle between their unoriented lines. A(s,e) means some pair with separation s differs by at most e in each labelled probability.")),
            Describe.Lean(DescribeId.Create("native-reference-resolution"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/NativeReferenceResolution.reference_resolution"),
                H("The complete attainable separation range"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("A"), Open, F.Id("s"), Comma, F.Id("e"), Close, Sp, Leftrightarrow, Sp,
                    D(0), Le, Sp, F.Id("s"), Le, Sp, D(1), Sp, Land, Sp, D(0), Le, Sp, F.Id("e"),
                    Sp, Land, Sp, F.Id("s"), Caret, D(2), Le, Sp, D(5), F.Id("e"), Caret, D(2)))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For every pair, the squared determinant is exactly (ΔU)²+4(ΔV)². Expand the products and use both unit norm equations. The identity proves the budget bound, and the dot product identity bounds s by one. At zero coordinate discrepancy only a common unoriented line is possible.")),
                    Paragraph(Text("For attainment set k=1/√5 and m=√(1−s²). The doubled-angle coordinates of the two desired unit directions are k(−2m+s,m+2s) and k(−2m−s,m−2s). Each point has squared norm one. A doubled-angle point (x,y) lifts to a unit reference by taking c=√((1+x)/2) and d=y/(2c) when x>−1. At x=−1 take (0,1). Their native probabilities are (1+x)/2 and (1+y)/4. Both coordinate differences between the constructed references equal ks, so they realize the claimed separation.")),
                    Paragraph(Text("If each reported probability has closed absolute uncertainty r, two exact pairs can produce the same report exactly when both coordinate differences are at most 2r. Taking the coordinate midpoints then gives a common report. The largest possible sine separation is min(1,2√5 r). Perpendicular reference lines first admit a shared report at r=1/(2√5). The underlying reference calibration is used before the independent balanced-pilot exposures in the book’s mounting experiment. https://github.com/the-omega-institute/trureturing/issues/38474#issuecomment-7352486675"))),
                DescribeRole.Theorem))));
}
