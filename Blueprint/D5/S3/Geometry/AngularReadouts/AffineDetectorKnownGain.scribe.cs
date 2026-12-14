using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class AffineDetectorKnownGainDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An affine scalar detector has an unknown bias and a supplied positive gain. We classify its matched readings and determine the minimum size of a fixed table that identifies every rotation.",
        H("Affine detector with known gain"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-fit-iff"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/AffineDetectorKnownGain.matched_fit_iff"),
                H("Exact image and rotation fibers for matched readings"),
                StatementSource.FromAuthor(Disp(Seq(
                    Begin, Grp(F.Id("aligned")),
                    Amp, F.Id("w"), Eq, D(0), Rightarrow, Sp, F.Id("F"), Eq, F.Id("F0"), Comma, RowBreak,
                    Amp, F.Id("w"), Underscore, D(1), Plus, F.Id("w"), Underscore, D(2), Neq, D(0),
                    Rightarrow, Sp, F.Id("F"), Eq, F.Id("F1"), Comma, RowBreak,
                    Amp, F.Id("w"), Neq, D(0), Sp, Land, Sp, F.Id("w"), Underscore, D(1), Plus,
                    F.Id("w"), Underscore, D(2), Eq, D(0), Rightarrow, Sp, F.Id("F"), Eq, F.Id("F2"),
                    End, Grp(F.Id("aligned"))))), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let A and B be the two reading pairs from the coordinate pointers on the reference and transported routes. With j=(1,1), put w=A−B, m=(A+B)/2 and C=g²−‖w‖²/4. For a bias z the centered midpoint is n=m−zj. The two coefficient vectors are d=n+w/2 and v=n−w/2. They both have squared gain g² exactly when n·w=0 and ‖n‖²=C.")),
                    Paragraph(Text("The rotation takes v to d. The cosine is d·v/g²=1−‖w‖²/(2g²) and the sine is det(v,d)/g²=det(n,w)/g². This fixes the cosine across a whole rotation fiber.")),
                    Paragraph(Text("Let F be the rotation fiber. The first branch F0 is empty if (A₁−A₂)²>2g² and consists of the identity otherwise. In the second branch, orthogonality forces z=(m·w)/(w₁+w₂). The fiber F1 is empty if this bias fails the squared norm equation and consists of the single rotation specified by the cosine and sine above otherwise.")),
                    Paragraph(Text("The third branch F2 is empty unless m·w=0 and C≥0. In that feasible case the centered midpoint is n=tj with t=±√(C/2). At C=0 the fiber consists of the half-turn. For C>0 the two sines are nonzero and opposite, giving exactly two distinct inverse rotations."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-shot-collision"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/AffineDetectorKnownGain.four_shot_collision"),
                H("Four or fewer fixed shots always have a collision"),
                StatementSource.FromAuthor(Disp(Seq(
                    Begin, Grp(F.Id("aligned")),
                    Amp, Forall, Sp, F.Id("g"), Gt, D(0), Comma, Quad, Forall, Sp,
                    F.Id("L"), Comma, F.Id("M"), Comma, Sp, Bar, F.Id("L"), Bar, Plus,
                    Bar, F.Id("M"), Bar, Le, D(4), Rightarrow, RowBreak,
                    Amp, Exists, Sp, F.Id("d"), Underscore, Plus, Comma, F.Id("d"), Underscore, Minus,
                    Comma, F.Id("q"), Underscore, Plus, Comma, F.Id("q"), Underscore, Minus, Comma, Sp,
                    F.Id("G"), Open, F.Id("d"), Underscore, Plus, Close, Eq,
                    F.Id("G"), Open, F.Id("d"), Underscore, Minus, Close, Eq,
                    F.Id("g"), Caret, D(2), Comma, RowBreak,
                    Amp, F.Id("q"), Underscore, Plus, Neq, Sp, F.Id("q"), Underscore, Minus,
                    Sp, Land, Sp, F.Id("Y"), Open, F.Id("d"), Underscore, Plus, Comma,
                    F.Id("q"), Underscore, Plus, Close, Eq,
                    F.Id("Y"), Open, F.Id("d"), Underscore, Minus, Comma,
                    F.Id("q"), Underscore, Minus, Close,
                    End, Grp(F.Id("aligned"))))), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A fixed table consists of ordered reference and transported unit-pointer lists L and M. Here G is the detector’s squared gain and Y is the grouped readout for that table. Grouping a table by its two known routes preserves reading equality, including repeated pointers and empty lists. At every supplied gain g>0, there are two detectors of squared gain g² and distinct rotations with identical readings in any table of total length at most four.")),
                    Paragraph(Text("If a route has a common perpendicular, use opposite vectors of length g on that route and keep the other route fixed. Both biases are zero. Otherwise each route has two independent pointers. For each route there is a vector pairing to one with both pointers. Opposite small displacements along these vectors are canceled by the bias. The two coefficient pairs have determinants of strictly opposite sign across the two worlds, which excludes a common proper rotation.")),
                    Paragraph(Text("Five shots suffice. The design uses the first coordinate pointer, its negative, and the second coordinate pointer on the reference route, then both coordinate pointers on the transported route. The antipodal reference pair fixes the bias. On data from a detector of gain g>0 the calibrated squared gain is g², so the five-shot inverse gives a unique rotation. Together with the fixed-table collision, this makes five the exact minimum. "),
                        Ref("D5/S3/Geometry/AngularReadouts/SingleAxisPhaseInversion.five_exposure_inverse"))),
                DescribeRole.Theorem))));
}
