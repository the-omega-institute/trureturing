using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergSevenPartDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergSevenPart.";
    private static readonly Formula N = F.Id("n");
    private static readonly Formula Q = F.Id("q");
    private static readonly Formula A = F.Id("a");
    private static readonly Formula Compositions = new Formula.Apply(F.Id("P"), [N]);
    private static readonly Formula Exponent = new Formula.Apply(F.Id("s"), [A]);
    private static readonly Formula GeneratingSum = Seq(
        new Formula.Subscript(Sum, Seq(A, InMacro, Sp, Compositions)), new Formula.Power(Q, Exponent));
    private static readonly Formula Nat = F.Id("Nat");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Saturated cut ribbons realize the Gaussian quotient for seven ordered positive parts.",
        H("Prellberg’s Gaussian quotient for seven-part compositions"),
        Blocks(
            Describe.Lean(DescribeId.Create("positive-ordered-compositions"),
                DeclarationHandle.Create(Owner + "Composition"),
                H("Ordered positive compositions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The carrier with k cuts is the set of ordered (k+1)-tuples of "
                    + "positive natural parts whose sum is n. Write P(n) for the case k=6."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cut-lattice"),
                DeclarationHandle.Create(Owner + "Point"),
                H("Cut tuples"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The cut lattice consists of weakly increasing k-tuples with entries in [0,L]. "
                    + "Rank is the sum of the entries."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("composition-cut-equivalence"),
                DeclarationHandle.Create(Owner + "compositionEquiv"),
                H("The cut equivalence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The i-th cut is the sum of the first i parts minus i. The inverse adjoins "
                    + "the endpoints 0 and L=n−(k+1), takes successive differences, and adds one "
                    + "to each difference. Thus the sum of the adjusted partial sums is the cut rank."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("residual-anchors"),
                DeclarationHandle.Create(Owner + "Anchor"),
                H("Residual ribbon anchors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each residual ribbon is indexed by its first vertex. The classifier chooses "
                    + "the least occupied positive block and keeps every inactive cut fixed."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cut-partition"),
                DeclarationHandle.Create(Owner + "partitionEquiv"),
                H("Correction chain and residual ribbons"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For L≥7 divisible by seven, divide the positive alphabet into blocks "
                        + "of seven consecutive values. Subtract the selected block's least value "
                        + "from its active cuts and read them in coordinate order. The resulting "
                        + "weakly increasing tuple lies in T(k,6), where k is the number of active cuts "
                        + "and T(a,b) consists of a weakly increasing entries in [0,b].")),
                    Paragraph(Text(
                        "The two nontrivial base tables are T(2,5) and T(3,4). Transpose their "
                        + "Ferrers diagrams and the one-row base to obtain the other base rectangles. "
                        + "On a larger rectangle, split according to whether its last entry reaches "
                        + "the upper bound. The two inclusions preserve consecutive ranks and unit "
                        + "coordinate steps. Translating a local ribbon back preserves its active "
                        + "positions, block indices, inactive cuts and rank differences, so every "
                        + "vertex selects the same ribbon.")),
                    Paragraph(Text(
                        "The correction chain runs along (0,0,0,0,0,t) for 0≤t≤L, then along "
                        + "(0,0,0,0,s,L) for 1≤s≤7. The tail keeps its last cut fixed in either "
                        + "a higher block or the top slice of T(2,6) when L=7. With the origin, "
                        + "these whole ribbons form a chain of ranks 0 through L+7. The remaining "
                        + "vertices correspond bijectively to a residual anchor and a position "
                        + "from zero through six."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("seven-part-statistic"),
                DeclarationHandle.Create(Owner + "statistic"),
                H("The exponent on each composition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Put C=n+1. A correction vertex of rank j receives exponent 7j. A residual "
                    + "vertex of rank r+j on a ribbon starting at rank r receives exponent r+Cj."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("seven-part-generating-polynomial"),
                DeclarationHandle.Create(Owner + "compositionPolynomial"),
                H("The generating polynomial"),
                StatementSource.FromAuthor(Disp(All("n", Nat,
                    Seq(new Formula.Apply(F.Id("A"), [N]), Eq, GeneratingSum)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum the monomials over all of P(n) in the integer polynomial ring."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("seven-part-quotient-identity"),
                DeclarationHandle.Create(Owner + "composition_identity"),
                H("The cross-multiplied Gaussian identity and its denominator"),
                StatementSource.FromAuthor(Identity()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For n≥14 divisible by seven this is the seven-part noncoprime slice of "
                        + "Thomas Prellberg’s Problem 2 in §5 of A positivity conjecture of Prellberg "
                        + "and Stanton, arXiv:2610.26878v1. The Möbius correction is "
                        + "G(n/7−1,0)=1. The denominator S(7,1) has constant term one.")),
                    Paragraph(Text("Write S(r,d) for the sum of q^(jd) over 0≤j<r. The theorem "),
                        Ref("D5/S3/Combinatorics/CylindricPartition/LiUncuRectangle.gauss_rectangle"),
                        Text(" enumerates the reversed cut tuples by rank. If H sums the rank monomials "
                        + "of residual anchors, the rank polynomial is S(C,1)+S(7,1)H and the "
                        + "statistic polynomial is S(C,7)+S(7,C)H. The geometric-series identity "),
                        Ref("D5/S3/Combinatorics/Compositions/PrellbergFourPart.series_mul_step"),
                        Text(" gives S(7,1)S(C,7)=S(C,1)S(7,C) and hence the stated cross multiplication."))),
                DescribeRole.Theorem))));

    private static Formula Series(Formula count, Formula step) =>
        new Formula.Apply(F.Id("S"), [count, step]);

    private static Formula Identity()
    {
        var denominator = Series(D(7), D(1));
        var gaussian = new Formula.Apply(F.Id("G"), [Seq(N, Minus, D(1)), D(6)]);
        var conclusion = Seq(denominator, Thin, Open, GeneratingSum, Close, Eq, gaussian, Thin,
            Series(D(7), Seq(N, Plus, D(1))), Sp, Land, Sp, denominator, Neq, D(0));
        return Disp(All("n", Nat,
            Imp(And(new Formula.Relation(D(1, 4), FormulaRelationOperator.LessThanOrEqual, N),
                    new Formula.Relation(D(7), FormulaRelationOperator.Divides, N)), conclusion)));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [new Formula.BoundVariable(FormulaIdentifier.Create(name), type)], body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Imp(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);
}
