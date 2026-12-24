using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Digit.WeinsteinPartitions;

internal sealed class IntervalResidueBalanceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Digit/WeinsteinPartitions/IntervalResidueBalance.";
    private static readonly LibraryNoteRef Weinstein =
        LibraryNoteRef.Create("D5/L/Digit/weinstein2023fibonaccipartitions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A size-preserving correspondence transfers weighted recognition to partitions on finite Fibonacci index intervals.",
        H("Fibonacci Partitions on an Index Interval"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weinstein-interval-residue-count"),
                DeclarationHandle.Create(Prefix + "residueCount"),
                H("Counts of interval partitions by residue"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural shift, L, target, and residue, count the subsets of the positions "
                    + "i < L whose weights Nat.fib (shift + i + 2) sum to target and whose cardinality "
                    + "has the given remainder modulo three. Each position can be used at most once. "
                    + "A residue outside zero, one, and two has count zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("weinstein-interval-residue-balance"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Weinstein's Conjecture 3.3"),
                StatementSource.FromAuthor(ResultFormula()),
                AssessedProvenance.FromRepo(Weinstein),
                Blocks(
                    Paragraph(Text(
                        "Weinstein's fₖ is Nat.fib (k + 1) for k ≥ 1. With shift a − 1 and "
                        + "length L = b − a + 1, the available weights are exactly f_a through f_b. "
                        + "The bound includes both orders of each residue pair, and the product "
                        + "vanishes exactly when two counts agree.")),
                    Paragraph(Text(
                        "The interval transfer uses the fact that equality of two finite Fibonacci "
                        + "subset sums is invariant under shifting every index by the same amount. "
                        + "Carrying adjacent positions preserves every shifted sum, and Zeckendorf "
                        + "uniqueness identifies the resulting nonadjacent set at any fixed shift. "
                        + "When a partition exists, the canonical word for its unshifted sum fits "
                        + "in L + 1 bits and represents n at the required shift.")),
                    Paragraph(Text(
                        "The leading input bit is forced to zero to exclude the extra position. "
                        + "Reading it with the leading target bit starts the remaining L positions "
                        + "at A or B. The occupied positions give a bijection from the accepted input "
                        + "words to the interval partitions, preserving the number of ones as the "
                        + "number of parts. This identifies each residue count with the corresponding "
                        + "weighted recognizer count. If there is no interval partition, all three "
                        + "counts are zero."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("weinstein-2023-interval-partition-balance"),
                    ResolutionKind.Proved))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer"))
        ]));

    private static Formula ResultFormula()
    {
        var a = Id("a");
        var b = Id("b");
        var n = Id("n");
        var i = Id("i");
        var j = Id("j");
        var hypotheses = And(Less(Num(0), a), And(AtMost(a, b), Less(Num(0), n)));
        var count = Call("residueCount", Subtract(a, Num(1)), Add(Subtract(b, a), Num(1)), n);
        var bound = ForAll(["i", "j"], new Formula.Logic(
            And(Less(i, Num(3)), Less(j, Num(3))), FormulaLogicOperator.Implies,
            AtMost(Difference(i, j), Num(1))));
        var product = Multiply(Multiply(Difference(Num(0), Num(1)), Difference(Num(0), Num(2))),
            Difference(Num(1), Num(2)));

        return F.Disp(new Formula.Aligned([
            ForAll(["a", "b", "n"], F.Seq(hypotheses, F.Sp, F.Rightarrow)),
            F.Seq(F.Mathrm, F.Grp(F.Id("let")), F.Thin, Id("r"), F.Sp, F.Colon, F.Eq,
                F.Sp, count, F.Comma),
            F.Seq(F.Open, bound, F.Close, F.Sp, F.Land),
            Equal(product, Num(0)),
        ]));
    }

    private static Formula Difference(Formula i, Formula j) =>
        Subtract(IntegerCount(i), IntegerCount(j));

    private static Formula IntegerCount(Formula index) =>
        F.Seq(F.Open, new Formula.Apply(Id("r"), [index]), F.Colon, F.Sp,
            new Formula.Integers(), F.Close);

    private static Formula ForAll(string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. names.Select(name => new Formula.BoundVariable(
                FormulaIdentifier.Create(name), F.Seq(F.Mathbb, F.Grp(F.Id("N")))))], body);

    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);

    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
}
