using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergThirteenPartDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergThirteenPart.";
    private static readonly Formula N = F.Id("n");
    private static readonly Formula Q = F.Id("q");
    private static readonly Formula A = F.Id("a");
    private static readonly Formula Compositions = new Formula.Apply(F.Id("P"), [N]);
    private static readonly Formula Exponent = new Formula.Apply(F.Id("s"), [A]);
    private static readonly Formula GeneratingSum = Seq(
        new Formula.Subscript(Sum, Seq(A, InMacro, Sp, Compositions)), new Formula.Power(Q, Exponent));
    private static readonly Formula Nat = F.Id("Nat");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cyclic Dyck representatives give a direct statistic for the thirteen-part Gaussian quotient.",
        H("Prellberg’s Gaussian quotient for thirteen-part compositions"),
        Blocks(
            Describe.Lean(DescribeId.Create("strict-cuts"),
                DeclarationHandle.Create(Owner + "StrictCuts"),
                H("Strict cuts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A cut tuple contains twelve distinct values in increasing order from zero through n−2. "
                    + "Its rank is the sum of the cuts minus 66."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("composition-to-strict-cuts"),
                DeclarationHandle.Create(Owner + "compositionStrictCuts"),
                H("Ordered compositions and their cuts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write P(n) for the ordered positive compositions of n into thirteen parts. "
                    + "For each of the first twelve prefixes, subtract one from its sum to get the "
                    + "corresponding strict cut. Adjacent differences after adjoining the endpoints "
                    + "−1 and n−1 recover the parts."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("thirteen-part-statistic"),
                DeclarationHandle.Create(Owner + "statistic"),
                H("The exponent rule"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The initial interval is 0 through 11, followed by full blocks of "
                        + "thirteen slots. If all cuts are initial, the exponent is zero. Otherwise "
                        + "fix the first occupied full block and the cuts outside it. Apply "),
                        Ref("D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.orbitEquiv"),
                        Text(" to the k cuts in that block. Let b be the rank obtained by replacing "
                            + "those cuts with its k least slots, let h be the representative's weight, "
                            + "and let j be the phase. The exponent is b+h+(n+1)j in a residual orbit "
                            + "and 13(b+h+j) in a correction orbit.")),
                    Paragraph(Text("The regular correction orbits fix cuts 0 through 10 and use one "
                        + "slot in each block. Their effective ranks b+h+j cover 1 through n−13. "
                        + "For n=26 the extra orbit fixes 0 through 9 and uses the two-cut representative "
                        + "at slots 6 and 12 of the first block. Its b and h are 4 and 10. "
                        + "For n≥39 it fixes 0 through 9 and n−3 and uses one slot in the first "
                        + "block, with b=n−12 and h=0. In both cases its effective ranks run "
                        + "from n−12 through n. The outside cuts or the occupancy distinguish "
                        + "the extra orbit from the regular ones."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("thirteen-part-generating-polynomial"),
                DeclarationHandle.Create(Owner + "compositionPolynomial"),
                H("The generating polynomial"),
                StatementSource.FromAuthor(Disp(All("n", Nat,
                    Seq(new Formula.Apply(F.Id("A"), [N]), Eq, GeneratingSum)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum the monomials over P(n) in the integer polynomial ring."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("thirteen-part-quotient-identity"),
                DeclarationHandle.Create(Owner + "composition_identity"),
                H("The cross-multiplied Gaussian identity"),
                StatementSource.FromAuthor(Identity()), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "This is the noncoprime thirteen-part case of Thomas Prellberg’s Problem 2 "
                        + "in §5 of A positivity conjecture of Prellberg and Stanton, "
                        + "arXiv:2610.26878v1. The odd part count lies outside the exceptional "
                        + "pairs of Theorem 1. The paper's Möbius correction equals one because "
                        + "its degree index is zero.")),
                    Paragraph(Text("Write G(N,k) for the Gaussian polynomial and let S(r,d) sum "
                        + "q^(jd) for 0≤j<r. The theorem "),
                        Ref("D5/S3/Combinatorics/Compositions/PrellbergSevenPart.gauss_lattice"),
                        Text(" enumerates the cut ranks. With the first block and outside cuts fixed, "
                            + "the local census replaces raw ranks by b+h+j with the same multiplicities. "
                            + "Put C=n+1 and let W sum q^(b+h) over residual representatives. The full "
                            + "rank polynomial is S(C,1)+S(13,1)W and the statistic polynomial is "
                            + "S(C,13)+S(13,C)W. Applying "),
                        Ref("D5/S3/Combinatorics/Compositions/PrellbergFourPart.series_mul_step"),
                        Text(" gives S(13,1)S(C,13)=S(C,1)S(13,C). The denominator "
                            + "S(13,1) has constant term one."))),
                DescribeRole.Theorem))));

    private static Formula Series(Formula count, Formula step) =>
        new Formula.Apply(F.Id("S"), [count, step]);

    private static Formula Identity()
    {
        var denominator = Series(D(1, 3), D(1));
        var gaussian = new Formula.Apply(F.Id("G"), [Seq(N, Minus, D(1)), D(1, 2)]);
        var conclusion = Seq(denominator, Thin, Open, GeneratingSum, Close, Eq, gaussian, Thin,
            Series(D(1, 3), Seq(N, Plus, D(1))), Sp, Land, Sp, denominator, Neq, D(0));
        return Disp(All("n", Nat,
            Imp(And(new Formula.Relation(D(2, 6), FormulaRelationOperator.LessThanOrEqual, N),
                    new Formula.Relation(D(1, 3), FormulaRelationOperator.Divides, N)), conclusion)));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [new Formula.BoundVariable(FormulaIdentifier.Create(name), type)], body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Imp(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);
}
