using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions;

internal sealed class CastanoBernardLucaPartitionRatioRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.";
    private const string ProblemSlug = "castano-bernard-luca-partition-ratio-conjecture";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Analysis/castanobernardluca2021partitionratios");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Allowed parts in growing blocks force arbitrarily late increases in the partition ratio.",
        H("A counterexample to the Castaño–Bernard–Luca partition-ratio conjecture"), Blocks(
            Entry("coefficient", "The restricted partition coefficient", CoefficientDefinition(),
                "Nat.Partition.restricted keeps the positive multisets of sum n whose parts belong to A. Its cardinality is the coefficient of degree n in the ordinary Euler product for A. The decision instance for membership is classical.", DescribeRole.Definition),
            Entry("ratio", "The ratio at k = 0", RatioDefinition(),
                "Multiplication of the ordinary Euler product by 1 − X gives the numerator. The zero extension at degree −1 handles n = 0. The formula uses rational division, with the conjecture comparing ratios where both denominators are positive.", DescribeRole.Definition),
            Entry("claim", "Eventual strict decrease under all deletion conditions",
                Equal(Typed(Q("claim"), Q("Prop")), Parenthesized(Claim())),
                "At k = 0 the hypotheses require every Pⱼ for j ≥ 1. The extended cardinality of A exceeds j and every common natural divisor of the remaining parts after a j-element deletion is 1. Adjacent comparisons express the eventual strict decrease asserted in Conjecture 1.", DescribeRole.Definition),
            Entry("result", "The ratios increase at arbitrarily large indices",
                new Formula.Not(Parenthesized(Claim())),
                "Start from the allowed parts 1, 2 and 3. At degrees below twice a new block's least part, a partition uses at most one part from that block. Splitting off this part adds a partial sum of old coefficients. Bounds from the exact two-and-three-part count let the new second difference dominate the product of the first differences after multiplication by the center coefficient. This proves strict log-convexity at the selected triple.", DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(ProblemSlug), ResolutionKind.Refuted)),
            Paragraph(Text("Each later block starts above the previous selected triple, preserving all three coefficients. The union is infinite, and every finite deletion leaves a consecutive pair with gcd one. The part 1 makes all coefficients positive. Cross multiplication then gives strict increases of the paper's ratio above any proposed cutoff. Since the conjecture ranges over all integral k, the single specialization k = 0 refutes it.")),
            Paragraph(Text("Source for the assertion and the coefficient convention "), Ref("D5/L/Analysis/castanobernardluca2021partitionratios"))
        ), []));

    private static DocumentBlock Entry(string name, string title, Formula formula, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
            DescribeId.Create("castano-bernard-luca-" + name), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.FromAuthor(Disp(formula)),
            role == DescribeRole.Theorem ? AssessedProvenance.FromRepo(Source) : AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula CoefficientDefinition()
    {
        var partition = At(Q("Nat", "Partition", "restricted"), X("n"),
            Seq(LambdaLower, Sp, Typed(X("a"), Nat()), Sp, Mapsto, Sp, Member(X("a"), X("A"))));
        return All("A", PartsSet(), All("n", Nat(),
            Equal(P(X("n")), At(Q("Finset", "card"), Parenthesized(partition)))));
    }

    private static Formula RatioDefinition()
    {
        var n = X("n");
        var previous = Seq(Begin, Grp(X("cases")), D(0), Amp, Equal(n, D(0)), RowBreak,
            Rational(P(Subtract(n, D(1)))), Amp, Seq(F.Text, Grp(X("otherwise"))), End, Grp(X("cases")));
        return All("A", PartsSet(), All("n", Nat(),
            Equal(At(Q("ratio"), X("A"), n),
                new Formula.Fraction(Subtract(Rational(P(n)), previous), Rational(P(n))))));
    }

    private static Formula Claim()
    {
        var a = X("a");
        var A = X("A");
        var S = X("S");
        var j = X("j");
        var d = X("d");
        var n = X("n");
        var Qn = Add(n, D(1));
        var deletion = All("a", Nat(), ImpliesTo(Member(a, Seq(A, Sp, Setminus, Sp, AsSet(S))),
            Rel(d, FormulaRelationOperator.Divides, a)));
        var divisors = All("d", Nat(), ImpliesTo(deletion, Equal(d, D(1))));
        var deleted = All("S", At(Q("Finset"), Nat()),
            ImpliesTo(Equal(At(Q("Finset", "card"), S), j),
            ImpliesTo(Seq(AsSet(S), Sp, Subseteq, Sp, A), divisors)));
        var allDeletions = All("j", Nat(), ImpliesTo(Less(D(0), j),
            new Formula.Logic(Less(Typed(j, Seq(Nat(), Infty)), At(Q("Set", "encard"), A)),
                FormulaLogicOperator.And, deleted)));
        var adjacent = Less(At(Q("ratio"), A, Qn), At(Q("ratio"), A, n));
        var positive = ImpliesTo(Less(D(0), P(n)), ImpliesTo(Less(D(0), P(Qn)), adjacent));
        var comparisons = All("n", Nat(), ImpliesTo(
            Rel(X("N"), FormulaRelationOperator.LessThanOrEqual, n), ImpliesTo(Less(D(0), n), positive)));
        return All("A", PartsSet(),
            ImpliesTo(All("a", Nat(), ImpliesTo(Member(a, A), Less(D(0), a))),
                ImpliesTo(allDeletions, Bind(FormulaQuantifier.Exists, "N", Nat(), comparisons))));
    }

    private static Formula X(string name) => F.Id(name);
    private static Formula Nat() => Seq(Mathbb, Grp(X("N")));
    private static Formula Rat() => Seq(Mathbb, Grp(X("Q")));
    private static Formula PartsSet() => At(Q("Set"), Nat());
    private static Formula AsSet(Formula value) => Typed(value, PartsSet());
    private static Formula Rational(Formula value) => Typed(value, Rat());
    private static Formula P(Formula index) => At(Q("coefficient"), X("A"), index);
    private static Formula Q(params string[] names)
    {
        var parts = new System.Collections.Generic.List<Formula>();
        foreach (var name in names)
        {
            if (parts.Count != 0) parts.Add(Dot);
            parts.Add(X(name));
        }
        return Seq(Operatorname, Grp(Seq([.. parts])));
    }
    private static Formula At(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Parenthesized(Formula formula) => Seq(Left, Open, formula, Right, Close);
    private static Formula Typed(Formula value, Formula type) => Parenthesized(Seq(value, Sp, Colon, Sp, type));
    private static Formula All(string name, Formula type, Formula body) => Bind(FormulaQuantifier.ForAll, name, type, body);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);
    private static Formula ImpliesTo(Formula hypothesis, Formula conclusion) =>
        new Formula.Logic(hypothesis, FormulaLogicOperator.Implies, conclusion);
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Member(Formula left, Formula right) => Rel(left, FormulaRelationOperator.MemberOf, right);
    private static Formula Less(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThan, right);
}
