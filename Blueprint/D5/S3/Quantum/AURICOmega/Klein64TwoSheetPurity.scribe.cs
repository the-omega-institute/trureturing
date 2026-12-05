using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class Klein64TwoSheetPurityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity.";
    private const string Request = "https://github.com/the-omega-institute/trureturing-requests/issues/1452";
    private const string ReachabilityRequest = "https://github.com/the-omega-institute/trureturing-requests/issues/1485";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Averaging the 64 native quaternion gates retains the trace of each block. "
        + "The block traces determine purity and give the exact reachable set at every positive depth.",
        H("Purity of the two-sheet quaternion channel"),
        Blocks(
            Paragraph(Text(
                "Each sheet carries the four rational quaternion coordinates in the order 1, i, j, k. "
                + "The channel and its purity question come from Quantum Geometry, §39.11.3, "
                + "as specified in formalization request " + Request + ".")),
            Describe.Lean(
                DescribeId.Create("uniform-gate-twirl"),
                DeclarationHandle.Create(Module + "uniform_gate_twirl"),
                H("The uniform gate average on a quaternion matrix block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Choose the left and right rotors independently and uniformly among the eight "
                    + "Hurwitz units with real part 1/2. The resulting gate G multiplies a quaternion "
                    + "on the left by the first rotor and on the right by the conjugate of the second. "
                    + "For every rational four-by-four matrix X, the mean of G X Gᵀ is tr(X) I₄/4. "
                    + "In particular, this holds for a nonsymmetric block between the two sheets, "
                    + "because both sheets use the same draw of G."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-sheet-purity"),
                DeclarationHandle.Create(Module + "two_sheet_purity"),
                H("Purity of the averaged state after any positive number of steps"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Each step draws a fresh gate, applies it to both sheets, swaps the sheets "
                        + "and sends each quaternion q to its conjugate times i on the right. "
                        + "Dephasing then multiplies every off-diagonal entry in the full "
                        + "eight-dimensional coordinate basis by the same factor r = 1 − η.")),
                    Paragraph(Text(
                        "For any rational eight-by-eight input, let a, b, c, d be its four block "
                        + "traces in row order. At depth n ≥ 1 the trace of the squared output is "
                        + "(a² + d² + 2 r²ⁿ b c)/4. Each swap interchanges the two diagonal traces "
                        + "and the two cross traces. Dephasing scales each cross trace by r.")),
                    Paragraph(Text(
                        "For a symmetric trace-one rational input, let a be the trace of the first "
                        + "diagonal block and c the trace of the upper cross-sheet block. The swap "
                        + "alternates the first-sheet mass between a and 1 − a. The cross-sheet trace "
                        + "after n steps is rⁿ c. From step n = 1 onward the purity of the averaged "
                        + "state is 1/8 + ((a − 1/2)² + (rⁿ c)²)/2.")),
                    Paragraph(Text(
                        "For a density input and rational dephasing strength 0 ≤ η ≤ 1, the two "
                        + "squares show that finite-step purity equals 1/8 exactly when a = 1/2 "
                        + "and either c = 0 or η = 1. If a = 1/2, c is nonzero and 0 < η < 1, "
                        + "the purity approaches 1/8 while staying above it at every finite step."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-sheet-reachability"),
                DeclarationHandle.Create(Module + "two_sheet_reachability"),
                H("Exact reachable states after any positive number of steps"),
                StatementSource.FromAuthor(ReachabilityFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let S(x,z) be the symmetric two-by-two matrix with diagonal entries "
                        + "(1 + z)/2 and (1 − z)/2 and off-diagonal entries x/2. "
                        + "The partial trace over the payload of a rational positive semidefinite "
                        + "trace-one input is S(x,z) with x² + z² ≤ 1. Conversely every rational "
                        + "point of that disk has the input S(x,z) ⊗ I₄/4.")),
                    Paragraph(Text(
                        "At positive depth n = k + 1, a disk point (x,z) gives the output "
                        + "S(rⁿ x,(−1)ⁿ z) ⊗ I₄/4. Each step multiplies x by r and reverses z. The physical dephasing model takes 0 ≤ r ≤ 1.")),
                    Paragraph(Text(
                        "An arbitrary rational eight-by-eight target is reachable exactly when "
                        + "it has the form output(X,Z) = S(X,Z) ⊗ I₄/4 and its coordinates satisfy the range "
                        + "condition. For nonzero rational r this is (X/rⁿ)² + Z² ≤ 1. "
                        + "For r = 0 it is X = 0 and Z² ≤ 1. Both cases include their boundaries. "
                        + "See formalization request " + ReachabilityRequest + "."))),
                DescribeRole.Theorem))));

    private static Formula ReachabilityFormula()
    {
        var r = F.Id("r");
        var k = F.Id("k");
        var m = F.Id("M");
        var n = F.Id("N");
        var x = F.Id("X");
        var z = F.Id("Z");
        var rationals = Seq(Mathbb, Grp(F.Id("Q")));
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var state = Seq(Operatorname, Grp(F.Id("Mat")), Underscore, Grp(D(8)),
            Open, rationals, Close);
        var depth = Seq(k, Sp, Plus, Sp, D(1));
        var iterate = Seq(Open, Operatorname, Grp(F.Id("step")), Underscore, Grp(r), Close,
            Caret, Grp(Circ, Open, depth, Close), Open, m, Close);
        var zSquared = Seq(z, Caret, Grp(D(2)));
        var scaledX = Seq(Open, Frac, Grp(x), Grp(r, Caret, Grp(depth)), Close, Caret, Grp(D(2)));

        return Disp(Seq(Begin, Grp(F.Id("aligned")),
            Amp, Forall, Sp, r, Sp, InMacro, Sp, rationals, Comma, Sp, k, Sp, InMacro, Sp, naturals,
            Comma, Sp, n, Sp, InMacro, Sp, state, Comma, RowBreak,
            Amp, Open, Exists, Sp, m, Sp, InMacro, Sp, state, Comma, Sp,
            Operatorname, Grp(F.Id("PSD")), Open, m, Close, Sp, Land, Sp,
            Operatorname, Grp(F.Id("tr")), Open, m, Close, Sp, Eq, Sp, D(1), Sp, Land, Sp,
            iterate, Sp, Eq, Sp, n, Close, RowBreak,
            Amp, Leftrightarrow, Sp, Open, Exists, Sp, x, Comma, Sp, z, Sp, InMacro, Sp, rationals,
            Comma, Sp, n, Sp, Eq, Sp, Operatorname, Grp(F.Id("output")), Open, x, Comma, Sp, z,
            Close, Sp, Land, RowBreak,
            Amp, Quad, Open, Open, r, Sp, Eq, Sp, D(0), Sp, Land, Sp, x, Sp, Eq, Sp, D(0),
            Sp, Land, Sp, zSquared, Sp, Le, Sp, D(1), Close, Sp, Lor, RowBreak,
            Amp, Quad, Open, r, Sp, Neq, Sp, D(0), Sp, Land, Sp, scaledX, Sp, Plus, Sp, zSquared,
            Sp, Le, Sp, D(1), Close, Close, Close, End, Grp(F.Id("aligned"))));
    }
}
