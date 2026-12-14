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
                StatementSource.FromAuthor(MatchedFitStatement()), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let A and B be the two reading pairs from the coordinate pointers on the reference and transported routes. With j=(1,1), put w=A−B, m=(A+B)/2 and C=g²−‖w‖²/4. For a bias z the centered midpoint is n=m−zj. The two coefficient vectors are d=n+w/2 and v=n−w/2. They both have squared gain g² exactly when n·w=0 and ‖n‖²=C.")),
                    Paragraph(Text("The rotation takes v to d. The cosine is d·v/g²=1−‖w‖²/(2g²) and the sine is det(v,d)/g²=det(n,w)/g². This fixes the cosine across a whole rotation fiber.")),
                    Paragraph(Text("For coincident pairs the fiber is empty if (A₁−A₂)²>2g² and consists of the identity up to and including equality. When w₁+w₂≠0, orthogonality forces z=z₀. The fiber is empty if this bias fails the squared norm equation and otherwise contains the single rotation with coordinates (c,s₀). In this feasible case C=0 gives the half-turn.")),
                    Paragraph(Text("The formulas use Lean’s real division and square root, with division by zero and the square root of a negative real both giving zero. The z₀ and s₀ values are used only when w₁+w₂≠0. For nonzero w with w₁+w₂=0, the fiber is empty unless m·w=0 and C≥0. In the feasible case the centered midpoint is n=tj with t=±√(C/2). At C=0 the fiber consists of the half-turn. For C>0 the two sines are nonzero and opposite, giving exactly two distinct inverse rotations."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-shot-collision"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/AffineDetectorKnownGain.four_shot_collision"),
                H("Four or fewer fixed shots always have an antipodal collision"),
                StatementSource.FromAuthor(Disp(Seq(
                    Begin, Grp(F.Id("aligned")),
                    Amp, Forall, Sp, Member(F.Id("g"), PositiveReals), Comma, Quad, Forall, Sp,
                    Member(Seq(F.Id("L"), Comma, F.Id("M")),
                        Seq(Mathrm, Grp(F.Id("List")), Open, Mathrm, Grp(F.Id("UnitPointer")), Close)),
                    Comma, RowBreak,
                    Amp, Bar, F.Id("L"), Bar, Plus,
                    Bar, F.Id("M"), Bar, Le, D(4), Rightarrow, RowBreak,
                    Amp, Exists, Sp, F.Id("d"), Underscore, Plus, Comma, F.Id("d"), Underscore, Minus,
                    Comma, F.Id("q"), Underscore, Plus, Comma, F.Id("q"), Underscore, Minus, Comma, Sp,
                    F.Id("G"), Open, F.Id("d"), Underscore, Plus, Close, Eq,
                    F.Id("G"), Open, F.Id("d"), Underscore, Minus, Close, Eq,
                    F.Id("g"), Caret, D(2), Comma, RowBreak,
                    Amp, Cosine(Parenthesized(Seq(F.Id("q"), Underscore, Minus))), Eq, Minus,
                    Cosine(Parenthesized(Seq(F.Id("q"), Underscore, Plus))), Sp, Land, Sp,
                    Sine(Parenthesized(Seq(F.Id("q"), Underscore, Minus))), Eq, Minus,
                    Sine(Parenthesized(Seq(F.Id("q"), Underscore, Plus))), Sp, Land, RowBreak,
                    Amp, F.Id("Y"), Underscore, Grp(F.Id("L"), Comma, F.Id("M")),
                    Open, F.Id("d"), Underscore, Plus, Comma,
                    F.Id("q"), Underscore, Plus, Close, Eq,
                    F.Id("Y"), Underscore, Grp(F.Id("L"), Comma, F.Id("M")),
                    Open, F.Id("d"), Underscore, Minus, Comma,
                    F.Id("q"), Underscore, Minus, Close,
                    End, Grp(F.Id("aligned"))))), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A fixed table consists of ordered reference and transported lists L and M of UnitPointer elements, the real pairs (x,y) with x²+y²=1. Here G is the detector’s squared gain and Y is the grouped readout for the indexed table. Grouping a table by its two known routes preserves reading equality, including repeated pointers and empty lists. At every supplied gain g>0, any table of total length at most four has two detector–rotation pairs with identical readings and antipodal rotations. Each detector has squared gain g².")),
                    Paragraph(Text("If a route has a common perpendicular, use opposite vectors of length g on that route and keep the other route fixed. Both biases are zero. Negating one coefficient vector negates both rotation coordinates, which are the dot product and the oriented determinant divided by g².")),
                    Paragraph(Text("Otherwise each route has two independent pointers. Let the vectors pairing to one with both pointers be a·e and b·f, where e and f are unit vectors and a,b>0. Write J for the positive quarter turn. Set t=g/√(a²+b²). Use bias ∓t, reference vector t(±a·e+b·J e), and transported vector t(±b·f−a·J f). All four vectors have length g. On either route the displacement pairs to ±t with each pointer, canceling the bias. The swapped transverse lengths and opposite orientations make the two dot products negatives of one another, and likewise the two oriented determinants.")),
                    Paragraph(Text("Five shots suffice. The design uses the first coordinate pointer, its negative, and the second coordinate pointer on the reference route, then both coordinate pointers on the transported route. The antipodal reference pair fixes the bias. On data from a detector of gain g>0 the calibrated squared gain is g², so the five-shot inverse gives a unique rotation. The antipodal rotations are distinct by the unit-circle equation, so the collision makes five the exact minimum. "),
                        Ref("D5/S3/Geometry/AngularReadouts/SingleAxisPhaseInversion.five_exposure_inverse"))),
                DescribeRole.Theorem))));

    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula PositiveReals => Seq(Reals, Underscore, Grp(Gt, D(0)));

    private static Formula Member(Formula value, Formula domain) => Seq(value, Sp, InMacro, Sp, domain);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Pair(Formula first, Formula second) => Parenthesized(Seq(first, Comma, second));
    private static Formula Square(Formula value) => Seq(value, Caret, D(2));
    private static Formula Index(Formula value, byte index) => Seq(value, Underscore, D(index));
    private static Formula Fraction(Formula numerator, Formula denominator) => Seq(Frac, Grp(numerator), Grp(denominator));
    private static Formula Fit(Formula rotation) => Seq(F.Id("F"), Parenthesized(rotation));
    private static Formula Cosine(Formula rotation) => Seq(rotation, Underscore, F.Id("c"));
    private static Formula Sine(Formula rotation) => Seq(rotation, Underscore, F.Id("s"));

    private static Formula Aligned(params Formula[] rows) =>
        new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]);

    private static Formula MatchedFitStatement()
    {
        var aPair = F.Id("A");
        var bPair = F.Id("B");
        var g = F.Id("g");
        var gSquared = Square(g);
        var w = F.Id("w");
        var w1 = Index(w, 1);
        var w2 = Index(w, 2);
        var m = F.Id("m");
        var m1 = Index(m, 1);
        var m2 = Index(m, 2);
        var remainingNorm = F.Id("C");
        var c = F.Id("c");
        var z0 = Index(F.Id("z"), 0);
        var s0 = Index(F.Id("s"), 0);
        var s = F.Id("s");
        var rotations = Seq(Mathcal, Grp(F.Id("R")));
        var identity = F.Id("I");
        var halfTurn = F.Id("H");
        var zeroPair = Pair(D(0), D(0));
        var q = F.Id("q");
        var p = F.Id("p");
        var r = F.Id("r");
        var z = F.Id("z");
        var a = F.Id("a");
        var b = F.Id("b");
        var wSum = Seq(w1, Plus, w2);
        var wNorm = Seq(Square(w1), Plus, Square(w2));
        var midpointDot = Seq(m1, w1, Plus, m2, w2);
        var centeredFirst = Parenthesized(Seq(m1, Minus, z0));
        var centeredSecond = Parenthesized(Seq(m2, Minus, z0));
        var coincidentTest = Seq(Square(Parenthesized(Seq(Index(aPair, 1), Minus, Index(aPair, 2)))),
            Le, D(2), gSquared);
        var unequalSumsTest = Seq(Square(centeredFirst), Plus, Square(centeredSecond), Eq, remainingNorm);
        var zeroSumTest = Seq(midpointDot, Eq, D(0), Sp, Land, Sp, D(0), Le, Sp, remainingNorm);
        var existsFit = Parenthesized(Seq(Exists, Sp, Member(q, rotations), Comma, Sp, Fit(q)));
        var perRotation = Seq(Forall, Sp, Member(q, rotations), Comma, Sp, Fit(q), Sp, Leftrightarrow, Sp);

        return Disp(Aligned(
            Seq(F.Text, Grp(F.Id("For"), Sp, F.Id("every")), Sp, Member(g, PositiveReals), Comma, Sp,
                Member(Seq(aPair, Comma, bPair), Square(Reals)), Comma, Sp, F.Text, Grp(F.Id("write"))),
            Seq(w, Eq, aPair, Minus, bPair, Comma, Quad, Sp, m, Eq, Fraction(Seq(aPair, Plus, bPair), D(2))),
            Seq(remainingNorm, Eq, gSquared, Minus, Fraction(wNorm, D(4)), Comma, Quad, Sp,
                c, Eq, D(1), Minus, Fraction(wNorm, Seq(D(2), gSquared))),
            Seq(z0, Eq, Fraction(midpointDot, wSum), Comma, Quad, Sp,
                s0, Eq, Fraction(Seq(centeredFirst, w2, Minus, centeredSecond, w1), gSquared)),
            Seq(s, Eq, Fraction(Seq(Sqrt, Grp(Fraction(remainingNorm, D(2))),
                Parenthesized(Seq(w2, Minus, w1))), gSquared)),
            Seq(rotations, Eq, Left, OpenBrace, Member(Pair(Cosine(q), Sine(q)), Square(Reals)),
                Sp, Mid, Sp, Square(Cosine(q)), Plus, Square(Sine(q)), Eq, D(1), Right, CloseBrace,
                Comma, Quad, Sp, identity, Eq, Pair(D(1), D(0)), Comma, Quad, Sp, halfTurn, Eq, Pair(Seq(Minus, D(1)), D(0))),
            Seq(Fit(q), Sp, Leftrightarrow, Sp,
                Exists, Sp, Member(Seq(z, Comma, a, Comma, b), Reals), Comma, Sp,
                Square(a), Plus, Square(b), Eq, gSquared, Sp, Land, Sp,
                aPair, Eq, Pair(Seq(z, Plus, a), Seq(z, Plus, b)), Sp, Land),
            Seq(Quad, Sp, bPair, Eq,
                Pair(Seq(z, Plus, a, Cosine(q), Plus, b, Sine(q)), Seq(z, Plus, b, Cosine(q), Minus, a, Sine(q)))),
            Seq(w, Eq, zeroPair, Sp, Longrightarrow, Sp, Left, OpenBracket, Aligned(
                Parenthesized(Seq(existsFit, Sp, Leftrightarrow, Sp, coincidentTest)),
                Seq(Land, Sp, Parenthesized(Seq(perRotation, coincidentTest, Sp, Land, Sp, q, Eq, identity)))),
                Right, CloseBracket),
            Seq(wSum, Neq, D(0), Sp, Longrightarrow, Sp, Left, OpenBracket, Aligned(
                Parenthesized(Seq(existsFit, Sp, Leftrightarrow, Sp, unequalSumsTest)),
                Seq(Land, Sp, Parenthesized(Seq(perRotation, unequalSumsTest,
                    Sp, Land, Sp, Cosine(q), Eq, c, Sp, Land, Sp, Sine(q), Eq, s0)))),
                Right, CloseBracket),
            Seq(w, Neq, zeroPair, Sp, Land, Sp, wSum, Eq, D(0), Sp, Longrightarrow, Sp,
                Left, OpenBracket, Aligned(
                    Parenthesized(Seq(existsFit, Sp, Leftrightarrow, Sp, zeroSumTest)),
                    Seq(Land, Sp, Parenthesized(Seq(perRotation, zeroSumTest,
                        Sp, Land, Sp, Cosine(q), Eq, c, Sp, Land, Sp,
                        Parenthesized(Seq(Sine(q), Eq, s, Sp, Lor, Sp, Sine(q), Eq, Minus, s))))),
                    Seq(Land, Sp, Left, Open, Aligned(
                        Seq(zeroSumTest, Sp, Longrightarrow, Sp, Exists, Sp,
                            Member(Seq(p, Comma, r), rotations), Comma, Sp, Fit(p), Sp, Land, Sp, Fit(r), Sp, Land),
                        Seq(Quad, Sp, Cosine(p), Eq, Cosine(r), Sp, Land, Sp, Sine(p), Eq, Minus, Sine(r), Sp, Land),
                        Seq(Quad, Sp, Parenthesized(Seq(p, Eq, r, Sp, Leftrightarrow, Sp, remainingNorm, Eq, D(0))),
                            Sp, Land, Sp,
                            Parenthesized(Seq(p, Eq, halfTurn, Sp, Leftrightarrow, Sp, remainingNorm, Eq, D(0))))),
                        Right, Close)),
                Right, CloseBracket)
        ));
    }
}
