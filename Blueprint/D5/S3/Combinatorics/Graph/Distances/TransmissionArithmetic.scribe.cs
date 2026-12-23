using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class TransmissionArithmeticDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quadratic expressions for path-arm charges.",
        H("Quadratic expressions for path-arm charges"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q"),
                DeclarationHandle.Create(Module + ".q"),
                H("Centered path polynomial"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, Varepsilon, Sp, F.Id("i"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp,
                    Close, Sp, Comma, Sp, F.Id("q"), Sp, Open, Sp, Varepsilon, Sp, Comma, Sp, F.Id("i"), Sp, Close, Sp,
                    Eq, Sp, F.Id("i"), Sp, Cdot, Sp, Open, Sp, F.Id("i"), Sp, Plus, Sp, Varepsilon, Sp, Minus, Sp,
                    D(1), Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "The two path parities share this quadratic in the distance rank."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prefixsquare"),
                DeclarationHandle.Create(Module + ".prefixSquare"),
                H("Quadratic prefix polynomial"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, Varepsilon, Sp, F.Id("i"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp,
                    Close, Sp, Comma, Sp, Named("prefixSquare"), Sp, Open, Sp, Varepsilon, Sp, Comma, Sp,
                    F.Id("i"), Sp, Close, Sp, Eq, Sp, F.Id("i"), Sp, Cdot, Sp, Open, Sp, F.Id("i"), Sp, Plus, Sp,
                    D(1), Sp, Close, Sp, Cdot, Sp, Open, Sp, D(2), Sp, Cdot, Sp, F.Id("i"), Sp, Plus, Sp, D(3), Sp,
                    Cdot, Sp, Varepsilon, Sp, Minus, Sp, D(2), Sp, Close, Sp, Slash, Sp, D(6)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "This cubic evaluates the prefix of the centered path polynomial."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sum-q"),
                DeclarationHandle.Create(Module + ".sum_q"),
                H("Summing centered path ranks"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, Varepsilon, Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp, Close, Sp,
                    Comma, Sp, Forall, Sp, Open, Sp, F.Id("i"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("N")), Sp,
                    Close, Sp, Comma, Sp, new Formula.Subscript(Sum, Grp(F.Id("j"), Sp, Lt, Sp, F.Id("i"))), Sp,
                    F.Id("q"), Sp, Open, Sp, Varepsilon, Sp, Comma, Sp, F.Id("j"), Sp, Plus, Sp, D(1), Sp, Close, Sp,
                    Eq, Sp, Named("prefixSquare"), Sp, Open, Sp, Varepsilon, Sp, Comma, Sp, F.Id("i"), Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "Successive differences of the cubic give the terms indexed from one through the prefix "
                        + "length."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rootsupport"),
                DeclarationHandle.Create(Module + ".rootSupport"),
                H("The support bound at height zero"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, Varepsilon, Sp, Kappa, Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp,
                    Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("r"), Sp, F.Id("M"), Sp, F.Id("d"), Sp,
                    F.Id("x"), Sp, F.Id("y"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("N")), Sp, Close, Sp, Comma, Sp,
                    D(0), Sp, Leq, Sp, Varepsilon, Sp, Land, Sp, D(0), Sp, Leq, Sp, Kappa, Sp, Leq, Sp, D(1), Sp,
                    Land, Sp, F.Id("x"), Sp, Leq, Sp, F.Id("M"), Sp, Land, Sp, F.Id("y"), Sp, Leq, Sp, F.Id("r"), Sp,
                    Implies, Sp, Named("prefixSquare"), Sp, Open, Sp, Varepsilon, Sp, Comma, Sp, F.Id("d"), Sp,
                    Close, Sp, Minus, Sp, Open, Sp, Named("prefixSquare"), Sp, Open, Sp, Varepsilon, Sp, Comma, Sp,
                    F.Id("r"), Sp, Plus, Sp, F.Id("x"), Sp, Close, Sp, Minus, Sp, Named("prefixSquare"), Sp, Open, Sp,
                    Varepsilon, Sp, Comma, Sp, F.Id("r"), Sp, Close, Sp, Minus, Sp, F.Id("x"), Sp, Cdot, Sp,
                    F.Id("r"), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp, Kappa, Sp, Close, Sp, Plus, Sp,
                    Named("prefixSquare"), Sp, Open, Sp, Varepsilon, Sp, Comma, Sp, F.Id("M"), Sp, Plus, Sp,
                    F.Id("y"), Sp, Close, Sp, Minus, Sp, Named("prefixSquare"), Sp, Open, Sp, Varepsilon, Sp,
                    Comma, Sp, F.Id("M"), Sp, Close, Sp, Minus, Sp, F.Id("y"), Sp, Cdot, Sp, F.Id("M"), Sp, Cdot, Sp,
                    Open, Sp, F.Id("M"), Sp, Plus, Sp, Varepsilon, Sp, Minus, Sp, Kappa, Sp, Close, Sp, Close, Sp,
                    Minus, Sp, Open, Sp, F.Id("d"), Sp, Minus, Sp, Open, Sp, F.Id("x"), Sp, Plus, Sp, F.Id("y"), Sp,
                    Close, Sp, Close, Sp, Cdot, Sp, F.Id("q"), Sp, Open, Sp, Varepsilon, Sp, Comma, Sp, F.Id("d"), Sp,
                    Close, Sp, Leq, Sp, D(0)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "The two cutoff increments dominate the cubic at their combined index. A tangent bound "
                        + "at the missing-arm length yields the inequality."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("g"),
                DeclarationHandle.Create(Module + ".g"),
                H("Integrated edge increment"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("n"), Sp, F.Id("s"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp,
                    Close, Sp, Comma, Sp, F.Id("g"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp, F.Id("s"), Sp, Close, Sp,
                    Eq, Sp, F.Id("s"), Sp, Cdot, Sp, Open, Sp, F.Id("n"), Sp, Minus, Sp, F.Id("s"), Sp, Minus, Sp,
                    D(1), Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "The difference between successive values is the transmission change across a cut of "
                        + "the corresponding size."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("topprefix"),
                DeclarationHandle.Create(Module + ".topPrefix"),
                H("Upper prefix polynomial"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("n"), Sp, F.Id("u"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp,
                    Close, Sp, Comma, Sp, Named("topPrefix"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp, F.Id("u"), Sp,
                    Close, Sp, Eq, Sp, F.Id("u"), Sp, Cdot, Sp, Open, Sp, F.Id("u"), Sp, Minus, Sp, D(1), Sp,
                    Close, Sp, Cdot, Sp, Open, Sp, D(3), Sp, Cdot, Sp, F.Id("n"), Sp, Minus, Sp, D(2), Sp, Cdot, Sp,
                    F.Id("u"), Sp, Minus, Sp, D(2), Sp, Close, Sp, Slash, Sp, D(6)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "This polynomial sums the integrated cut increments starting at index zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("bottomprefix"),
                DeclarationHandle.Create(Module + ".bottomPrefix"),
                H("Lower prefix polynomial"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("n"), Sp, F.Id("a"), Sp, F.Id("b"), Sp, Colon, Sp, Mathbb, Sp,
                    Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, Named("bottomPrefix"), Sp, Open, Sp, F.Id("n"), Sp,
                    Comma, Sp, F.Id("a"), Sp, Comma, Sp, F.Id("b"), Sp, Close, Sp, Eq, Sp, F.Id("b"), Sp, Cdot, Sp,
                    Open, Sp, F.Id("b"), Sp, Plus, Sp, D(1), Sp, Close, Sp, Cdot, Sp, Open, Sp, D(3), Sp, Cdot, Sp,
                    F.Id("n"), Sp, Minus, Sp, D(6), Sp, Cdot, Sp, F.Id("a"), Sp, Plus, Sp, D(2), Sp, Cdot, Sp,
                    F.Id("b"), Sp, Minus, Sp, D(2), Sp, Close, Sp, Slash, Sp, D(6)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "This polynomial sums the heights from the root end of an arm."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sum-g"),
                DeclarationHandle.Create(Module + ".sum_g"),
                H("Summing integrated cuts"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("n"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp, Close, Sp,
                    Comma, Sp, Forall, Sp, Open, Sp, F.Id("u"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("N")), Sp,
                    Close, Sp, Comma, Sp, new Formula.Subscript(Sum, Grp(F.Id("j"), Sp, Lt, Sp, F.Id("u"))), Sp,
                    F.Id("g"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp, F.Id("j"), Sp, Close, Sp, Eq, Sp,
                    Named("topPrefix"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp, F.Id("u"), Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "The upper prefix polynomial sums the integrated cut polynomial over the indicated "
                        + "range."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sum-bottom"),
                DeclarationHandle.Create(Module + ".sum_bottom"),
                H("Summing root-end heights"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("n"), Sp, F.Id("a"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp,
                    Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("b"), Sp, Colon, Sp, Mathbb, Sp,
                    Grp(F.Id("N")), Sp, Close, Sp, Comma, Sp,
                    new Formula.Subscript(Sum, Grp(F.Id("j"), Sp, Lt, Sp, F.Id("b"))), Sp, Open, Sp, F.Id("j"), Sp,
                    Plus, Sp, D(1), Sp, Close, Sp, Cdot, Sp, Open, Sp, F.Id("n"), Sp, Minus, Sp, D(2), Sp, Cdot, Sp,
                    F.Id("a"), Sp, Plus, Sp, F.Id("j"), Sp, Close, Sp, Eq, Sp, Named("bottomPrefix"), Sp, Open, Sp,
                    F.Id("n"), Sp, Comma, Sp, F.Id("a"), Sp, Comma, Sp, F.Id("b"), Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "The lower prefix polynomial sums the successive root-end arm heights before "
                        + "translation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("support"),
                DeclarationHandle.Create(Module + ".support"),
                H("Support at prescribed cutoff counts"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("n"), Sp, Alpha, Sp, Beta, Sp, F.Id("a"), Sp, F.Id("H"), Sp,
                    F.Id("b"), Sp, F.Id("u"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp,
                    Named("support"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp, Alpha, Sp, Comma, Sp, Beta, Sp,
                    Comma, Sp, F.Id("a"), Sp, Comma, Sp, F.Id("H"), Sp, Comma, Sp, F.Id("b"), Sp, Comma, Sp,
                    F.Id("u"), Sp, Close, Sp, Eq, Sp, F.Id("u"), Sp, Cdot, Sp, Open, Sp, F.Id("H"), Sp, Plus, Sp,
                    F.Id("g"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp, F.Id("a"), Sp, Close, Sp, Minus, Sp, Beta, Sp,
                    Close, Sp, Minus, Sp, Named("topPrefix"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp, F.Id("u"), Sp,
                    Close, Sp, Plus, Sp, F.Id("b"), Sp, Cdot, Sp, Open, Sp, Alpha, Sp, Minus, Sp, F.Id("H"), Sp,
                    Close, Sp, Minus, Sp, Named("bottomPrefix"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp, F.Id("a"), Sp,
                    Comma, Sp, F.Id("b"), Sp, Close, Sp, Minus, Sp, F.Id("a"), Sp, Cdot, Sp, Alpha))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "The expression adds the upper and lower hinge contributions at fixed counts and "
                        + "subtracts the arm length times the lower threshold."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("affine-support"),
                DeclarationHandle.Create(Module + ".affine_support"),
                H("Translation of fixed cutoffs"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("n"), Sp, Alpha, Sp, Beta, Sp, F.Id("a"), Sp, F.Id("H"), Sp,
                    F.Id("b"), Sp, F.Id("u"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp,
                    Named("support"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp, Alpha, Sp, Comma, Sp, Beta, Sp,
                    Comma, Sp, F.Id("a"), Sp, Comma, Sp, F.Id("H"), Sp, Comma, Sp, F.Id("b"), Sp, Comma, Sp,
                    F.Id("u"), Sp, Close, Sp, Eq, Sp, Named("support"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp,
                    Alpha, Sp, Comma, Sp, Beta, Sp, Comma, Sp, F.Id("a"), Sp, Comma, Sp, D(0), Sp, Comma, Sp,
                    F.Id("b"), Sp, Comma, Sp, F.Id("u"), Sp, Close, Sp, Plus, Sp, Open, Sp, F.Id("u"), Sp, Minus, Sp,
                    F.Id("b"), Sp, Close, Sp, Cdot, Sp, F.Id("H")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "Raising the attachment height at fixed counts gives the slope upper count minus lower "
                        + "count."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("adjacent-strict"),
                DeclarationHandle.Create(Module + ".adjacent_strict"),
                H("Increasing the arm length at strict cutoff balance"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, Alpha, Sp, Beta, Sp, F.Id("H"), Sp, Varepsilon, Sp, F.Id("b"), Sp, Ell, Sp,
                    F.Id("t"), Sp, F.Id("z"), Sp, F.Id("E"), Sp, F.Id("a"), Sp, F.Id("n"), Sp, Colon, Sp, Mathbb, Sp,
                    Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, D(0), Sp, Leq, Sp, Varepsilon, Sp, Land, Sp, D(0), Sp,
                    Leq, Sp, F.Id("b"), Sp, Land, Sp, D(1), Sp, Leq, Sp, Ell, Sp, Land, Sp, D(0), Sp, Leq, Sp,
                    F.Id("t"), Sp, Land, Sp, D(0), Sp, Leq, Sp, F.Id("z"), Sp, Land, Sp, F.Id("a"), Sp, Eq, Sp,
                    D(2), Sp, Cdot, Sp, F.Id("b"), Sp, Plus, Sp, Ell, Sp, Plus, Sp, F.Id("z"), Sp, Land, Sp,
                    F.Id("n"), Sp, Eq, Sp, D(2), Sp, Cdot, Sp, F.Id("a"), Sp, Plus, Sp, D(2), Sp, Plus, Sp, Open, Sp,
                    D(2), Sp, Cdot, Sp, Open, Sp, Ell, Sp, Plus, Sp, F.Id("t"), Sp, Close, Sp, Plus, Sp,
                    Varepsilon, Sp, Close, Sp, Land, Sp, Named("support"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp,
                    Alpha, Sp, Comma, Sp, Beta, Sp, Comma, Sp, F.Id("a"), Sp, Plus, Sp, D(1), Sp, Comma, Sp,
                    F.Id("H"), Sp, Comma, Sp, F.Id("b"), Sp, Comma, Sp, F.Id("b"), Sp, Plus, Sp, Ell, Sp, Close, Sp,
                    Leq, Sp, F.Id("E"), Sp, Land, Sp, Named("support"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp,
                    Alpha, Sp, Comma, Sp, Beta, Sp, Comma, Sp, F.Id("a"), Sp, Plus, Sp, D(1), Sp, Comma, Sp,
                    F.Id("H"), Sp, Comma, Sp, F.Id("b"), Sp, Plus, Sp, D(1), Sp, Comma, Sp, F.Id("b"), Sp, Plus, Sp,
                    Ell, Sp, Close, Sp, Leq, Sp, F.Id("E"), Sp, Land, Sp, Named("support"), Sp, Open, Sp,
                    F.Id("n"), Sp, Comma, Sp, Alpha, Sp, Comma, Sp, Beta, Sp, Comma, Sp, F.Id("a"), Sp, Plus, Sp,
                    D(1), Sp, Comma, Sp, F.Id("H"), Sp, Comma, Sp, F.Id("b"), Sp, Comma, Sp, F.Id("b"), Sp, Plus, Sp,
                    Ell, Sp, Plus, Sp, D(1), Sp, Close, Sp, Leq, Sp, F.Id("E"), Sp, Implies, Sp, Open, Sp,
                    F.Id("a"), Sp, Plus, Sp, D(1), Sp, Close, Sp, Cdot, Sp, Named("support"), Sp, Open, Sp,
                    F.Id("n"), Sp, Comma, Sp, Alpha, Sp, Comma, Sp, Beta, Sp, Comma, Sp, F.Id("a"), Sp, Comma, Sp,
                    F.Id("H"), Sp, Comma, Sp, F.Id("b"), Sp, Comma, Sp, F.Id("b"), Sp, Plus, Sp, Ell, Sp, Close, Sp,
                    Leq, Sp, F.Id("a"), Sp, Cdot, Sp, F.Id("E")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "Three cutoff choices on the longer arm give an upper bound on the shorter arm's "
                        + "support per vertex. Their nonnegative weighted sum controls the change in normalized "
                        + "support."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("adjacent-boundary"),
                DeclarationHandle.Create(Module + ".adjacent_boundary"),
                H("Increasing the arm length at saturated balance"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, Varepsilon, Sp, F.Id("d"), Sp, F.Id("a"), Sp, F.Id("n"), Sp, Alpha, Sp,
                    Beta, Sp, F.Id("H"), Sp, F.Id("b"), Sp, F.Id("u"), Sp, F.Id("E"), Sp, Colon, Sp, Mathbb, Sp,
                    Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, D(0), Sp, Leq, Sp, Varepsilon, Sp, Leq, Sp, D(1), Sp,
                    Land, Sp, D(1), Sp, Leq, Sp, F.Id("d"), Sp, Leq, Sp, F.Id("a"), Sp, Land, Sp, F.Id("H"), Sp,
                    Leq, Sp, F.Id("q"), Sp, Open, Sp, Varepsilon, Sp, Comma, Sp, F.Id("d"), Sp, Minus, Sp, D(1), Sp,
                    Close, Sp, Land, Sp, F.Id("n"), Sp, Eq, Sp, D(2), Sp, Cdot, Sp, F.Id("a"), Sp, Plus, Sp, D(2), Sp,
                    Cdot, Sp, F.Id("d"), Sp, Plus, Sp, Varepsilon, Sp, Land, Sp, F.Id("u"), Sp, Minus, Sp,
                    F.Id("b"), Sp, Eq, Sp, F.Id("d"), Sp, Land, Sp, Named("support"), Sp, Open, Sp, F.Id("n"), Sp,
                    Comma, Sp, Alpha, Sp, Comma, Sp, Beta, Sp, Comma, Sp, F.Id("a"), Sp, Comma, Sp, D(0), Sp,
                    Comma, Sp, F.Id("b"), Sp, Comma, Sp, F.Id("u"), Sp, Close, Sp, Leq, Sp, D(0), Sp, Land, Sp,
                    Named("support"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp, Alpha, Sp, Comma, Sp, Beta, Sp,
                    Comma, Sp, F.Id("a"), Sp, Plus, Sp, D(1), Sp, Comma, Sp, F.Id("H"), Sp, Comma, Sp, F.Id("b"), Sp,
                    Plus, Sp, D(1), Sp, Comma, Sp, F.Id("u"), Sp, Close, Sp, Leq, Sp, F.Id("E"), Sp, Implies, Sp,
                    Open, Sp, F.Id("a"), Sp, Plus, Sp, D(1), Sp, Close, Sp, Cdot, Sp, Named("support"), Sp, Open, Sp,
                    F.Id("n"), Sp, Comma, Sp, Alpha, Sp, Comma, Sp, Beta, Sp, Comma, Sp, F.Id("a"), Sp, Comma, Sp,
                    F.Id("H"), Sp, Comma, Sp, F.Id("b"), Sp, Comma, Sp, F.Id("u"), Sp, Close, Sp, Leq, Sp,
                    F.Id("a"), Sp, Cdot, Sp, F.Id("E")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "At saturated balance, adding the new lowest entry to the lower cutoff controls the "
                        + "normalized support."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("support-reindex"),
                DeclarationHandle.Create(Module + ".support_reindex"),
                H("Reindexing cutoff increments"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, Varepsilon, Sp, Kappa, Sp, F.Id("r"), Sp, F.Id("M"), Sp, F.Id("a"), Sp,
                    F.Id("d"), Sp, F.Id("b"), Sp, F.Id("u"), Sp, F.Id("H"), Sp, F.Id("x"), Sp, F.Id("y"), Sp,
                    Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, F.Id("a"), Sp, Eq, Sp,
                    F.Id("r"), Sp, Plus, Sp, F.Id("M"), Sp, Minus, Sp, F.Id("d"), Sp, Land, Sp, F.Id("x"), Sp, Eq, Sp,
                    F.Id("d"), Sp, Plus, Sp, F.Id("b"), Sp, Minus, Sp, F.Id("r"), Sp, Land, Sp, F.Id("y"), Sp, Eq, Sp,
                    F.Id("r"), Sp, Minus, Sp, F.Id("u"), Sp, Implies, Sp, Named("support"), Sp, Open, Sp, Open, Sp,
                    D(2), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp, F.Id("M"), Sp, Close, Sp, Plus, Sp,
                    Varepsilon, Sp, Close, Sp, Comma, Sp, Open, Sp, F.Id("r"), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp,
                    Plus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Comma, Sp, Open, Sp, F.Id("M"), Sp, Cdot, Sp, Open, Sp,
                    F.Id("M"), Sp, Plus, Sp, Varepsilon, Sp, Minus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Comma, Sp,
                    F.Id("a"), Sp, Comma, Sp, F.Id("H"), Sp, Comma, Sp, F.Id("b"), Sp, Comma, Sp, F.Id("u"), Sp,
                    Close, Sp, Eq, Sp, Named("prefixSquare"), Sp, Open, Sp, Varepsilon, Sp, Comma, Sp, F.Id("d"), Sp,
                    Close, Sp, Minus, Sp, Open, Sp, Named("prefixSquare"), Sp, Open, Sp, Varepsilon, Sp, Comma, Sp,
                    F.Id("r"), Sp, Plus, Sp, F.Id("x"), Sp, Close, Sp, Minus, Sp, Named("prefixSquare"), Sp, Open, Sp,
                    Varepsilon, Sp, Comma, Sp, F.Id("r"), Sp, Close, Sp, Minus, Sp, F.Id("x"), Sp, Cdot, Sp, Open, Sp,
                    F.Id("r"), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp, Kappa, Sp, Close, Sp, Close, Sp,
                    Plus, Sp, Named("prefixSquare"), Sp, Open, Sp, Varepsilon, Sp, Comma, Sp, F.Id("M"), Sp, Plus, Sp,
                    F.Id("y"), Sp, Close, Sp, Minus, Sp, Named("prefixSquare"), Sp, Open, Sp, Varepsilon, Sp,
                    Comma, Sp, F.Id("M"), Sp, Close, Sp, Minus, Sp, F.Id("y"), Sp, Cdot, Sp, Open, Sp, F.Id("M"), Sp,
                    Cdot, Sp, Open, Sp, F.Id("M"), Sp, Plus, Sp, Varepsilon, Sp, Minus, Sp, Kappa, Sp, Close, Sp,
                    Close, Sp, Close, Sp, Minus, Sp, Open, Sp, F.Id("d"), Sp, Minus, Sp, Open, Sp, F.Id("x"), Sp,
                    Plus, Sp, F.Id("y"), Sp, Close, Sp, Close, Sp, Cdot, Sp, Open, Sp, F.Id("q"), Sp, Open, Sp,
                    Varepsilon, Sp, Comma, Sp, F.Id("d"), Sp, Close, Sp, Minus, Sp, F.Id("H"), Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "The change from cutoff counts to offsets in the full path rewrites the fixed-count "
                        + "support in terms of quadratic prefix polynomials."))),
                DescribeRole.Theorem))));
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
}
