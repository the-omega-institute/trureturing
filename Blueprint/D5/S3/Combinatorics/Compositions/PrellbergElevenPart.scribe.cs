using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergElevenPartDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergElevenPart.";
    private static readonly Formula N = F.Id("n");
    private static readonly Formula Q = F.Id("q");
    private static readonly Formula A = F.Id("a");
    private static readonly Formula Compositions = new Formula.Apply(F.Id("P"), [N]);
    private static readonly Formula Exponent = new Formula.Apply(F.Id("s"), [A]);
    private static readonly Formula GeneratingSum = Seq(
        new Formula.Subscript(Sum, Seq(A, InMacro, Sp, Compositions)), new Formula.Power(Q, Exponent));
    private static readonly Formula Nat = F.Id("Nat");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict cut ribbons give a direct statistic for the eleven-part Gaussian quotient.",
        H("Prellberg’s Gaussian quotient for eleven-part compositions"),
        Blocks(
            Describe.Lean(DescribeId.Create("strict-cuts"),
                DeclarationHandle.Create(Owner + "StrictCuts"),
                H("Strict cuts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A cut tuple contains ten distinct values in increasing order from zero through n−2. "
                    + "Its rank is the sum of the cuts minus 45."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("composition-to-strict-cuts"),
                DeclarationHandle.Create(Owner + "compositionStrictCuts"),
                H("Ordered compositions and their cuts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write P(n) for the ordered positive compositions of n into eleven parts. "
                    + "For each of the first ten prefixes, subtract one from its sum to get the "
                    + "corresponding strict cut. Adjacent differences after adjoining the endpoints "
                    + "−1 and n−1 recover the parts."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("strict-cut-partition"),
                DeclarationHandle.Create(Owner + "partitionEquiv"),
                H("Correction vertices and residual ribbons"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The initial interval contains the ten cuts 0 through 9. The remaining "
                        + "alphabet consists of consecutive blocks of eleven. The first occupied "
                        + "full block and the cuts outside it are fixed throughout each local ribbon. "
                        + "Subtracting the block's lower endpoint gives a proper nonempty subset of "
                        + "the eleven local positions. Translating back adds the same amount to the "
                        + "cut sum at every phase. The local partition is supplied by "),
                        Ref("D5/S3/Combinatorics/Compositions/PrellbergElevenPartRibbons.localRibbon"),
                        Text(". The cut partition uses its membership, length, validity and "
                            + "stability laws. The weight comparison uses its consecutive ranks.")),
                    Paragraph(Text(
                        "The correction starts with the all-remainder tuple and the ribbons with "
                        + "initial cuts 0 through 8. Together they cover ranks 0 through n−11. "
                        + "For n≥33 the last correction ribbon fixes cuts 0 through 7 and n−3, "
                        + "and varies a single cut in the first full block. For n=22 the last "
                        + "correction ribbon fixes cuts 0 through 7 and varies two cuts in the "
                        + "only full block along the path from (10,19) to (19,20). "
                        + "In both cases the last ribbon covers ranks n−10 through n. "
                        + "Every other tuple has a unique residual ribbon and phase."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("eleven-part-statistic"),
                DeclarationHandle.Create(Owner + "statistic"),
                H("The exponent rule"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Put C=n+1. A correction vertex of rank j receives exponent 11j. "
                    + "A residual vertex of rank r+j on a ribbon with initial rank r receives "
                    + "exponent r+Cj. The rule uses the input cuts, the rank test for correction "
                    + "membership and a lookup within the selected block."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("eleven-part-generating-polynomial"),
                DeclarationHandle.Create(Owner + "compositionPolynomial"),
                H("The generating polynomial"),
                StatementSource.FromAuthor(Disp(All("n", Nat,
                    Seq(new Formula.Apply(F.Id("A"), [N]), Eq, GeneratingSum)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum the monomials over P(n) in the integer polynomial ring."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("eleven-part-quotient-identity"),
                DeclarationHandle.Create(Owner + "composition_identity"),
                H("The cross-multiplied Gaussian identity"),
                StatementSource.FromAuthor(Identity()), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "This is the noncoprime eleven-part case of Thomas Prellberg’s Problem 2 "
                        + "in §5 of A positivity conjecture of Prellberg and Stanton, "
                        + "arXiv:2610.26878v1. The odd part count lies outside the exceptional "
                        + "pairs of Theorem 1. The paper's Möbius correction equals one because "
                        + "its degree index is zero.")),
                    Paragraph(Text("Write G(N,k) for the Gaussian polynomial and let S(r,d) sum "
                        + "q^(jd) for 0≤j<r. The theorem "),
                        Ref("D5/S3/Combinatorics/CylindricPartition/LiUncuRectangle.gauss_rectangle"),
                        Text(" enumerates the cut ranks. If W sums q^r over the residual starting "
                            + "ranks, the rank polynomial is S(C,1)+S(11,1)W and the statistic "
                            + "polynomial is S(C,11)+S(11,C)W. Applying "),
                        Ref("D5/S3/Combinatorics/Compositions/PrellbergFourPart.series_mul_step"),
                        Text(" gives S(11,1)S(C,11)=S(C,1)S(11,C). The denominator "
                            + "S(11,1) has constant term one."))),
                DescribeRole.Theorem))));

    private static Formula Series(Formula count, Formula step) =>
        new Formula.Apply(F.Id("S"), [count, step]);

    private static Formula Identity()
    {
        var denominator = Series(D(1, 1), D(1));
        var gaussian = new Formula.Apply(F.Id("G"), [Seq(N, Minus, D(1)), D(1, 0)]);
        var conclusion = Seq(denominator, Thin, Open, GeneratingSum, Close, Eq, gaussian, Thin,
            Series(D(1, 1), Seq(N, Plus, D(1))), Sp, Land, Sp, denominator, Neq, D(0));
        return Disp(All("n", Nat,
            Imp(And(new Formula.Relation(D(2, 2), FormulaRelationOperator.LessThanOrEqual, N),
                    new Formula.Relation(D(1, 1), FormulaRelationOperator.Divides, N)), conclusion)));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [new Formula.BoundVariable(FormulaIdentifier.Create(name), type)], body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Imp(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);
}
