using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.CayleyTables;

internal sealed class ChernevCayleyPrimeSquareLowerBoundDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquareLowerBound";
    private const string Order25 = "D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25";
    private static readonly LibraryNoteRef Chernev =
        LibraryNoteRef.Create("D5/L/FiniteGroups/chernevchernev2026cayleyfill");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A lower bound on the number of cells needed to identify a group of prime-square order.",
        H("A lower bound for identifying Cayley-table fillings at prime-square orders"),
        Blocks(Describe.Lean(DescribeId.Create("chernev-prime-square-lower-bound"),
            DeclarationHandle.Create(Module + ".succ_le_a_prime_sq"),
            H("Lower bound under the minor and label-pair inequalities"),
            StatementSource.FromAuthor(Disp(LowerBound())),
            AssessedProvenance.FromRepo(Chernev),
            Blocks(
                Paragraph(Text("Use the shared-label convention and minimum defined in "),
                    Ref(Order25 + ".a"), Text(". The realization permits any label for the identity.")),
                Paragraph(Text(
                    "For a prime p and a natural number k satisfying the two strict inequalities, "
                    + "every realizable filling on at most k cells can be completed by both the cyclic "
                    + "and the elementary abelian group of order p squared. Their exponents are p squared and p, "
                    + "so an identifying filling must have at least k + 1 cells.")),
                Paragraph(Text(
                    "Use one variable for each label that occurs in the filling and one integral row per "
                    + "product equation. To count assignments that give two distinct labels the same value, "
                    + "append the row equating that pair. In either system, every square minor has "
                    + "absolute determinant at most two to the number of product rows selected. A nonzero "
                    + "minor of size equal to the rational rank is therefore invertible in both coefficient rings. "
                    + "The zero Schur complement over the rationals gives an integral adjugate identity. "
                    + "After reduction, the pivot gives equal solution counts in Z/(p²) and (Z/p)×(Z/p), "
                    + "with one free variable "
                    + "lost when the collision row raises the rank.")),
                Paragraph(Text(
                    "An injective solution in either ring excludes full-size collision sets. Each remaining "
                    + "collision set occupies a fraction 1/p² of the assignments in each ring. There are at "
                    + "most binomial(3k, 2) unordered pairs, so the union bound leaves an injective solution "
                    + "in both rings. The assignments extend to bijections on all labels. The full cyclic "
                    + "table gives an identifying filling, so the infimum is attained."))),
            DescribeRole.Theorem))));

    private static Formula LowerBound()
    {
        var p = F.Id("p");
        var k = F.Id("k");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var square = new Formula.Power(p, D(2));
        var minorBound = new Formula.Relation(new Formula.Power(D(2), k), FormulaRelationOperator.LessThan, p);
        var pairs = new Formula.Apply(F.Id("binomial"), [Seq(D(3), k), D(2)]);
        var pairBound = new Formula.Relation(pairs, FormulaRelationOperator.LessThan, square);
        var bound = new Formula.Relation(Add(k, D(1)), FormulaRelationOperator.LessThanOrEqual,
            new Formula.Apply(F.Id("a"), [square]));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("p"), naturals,
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("k"), naturals,
                Imp(new Formula.Apply(F.Id("Prime"), [p]), Imp(minorBound, Imp(pairBound, bound)))));
    }

    private static Formula Imp(Formula hypothesis, Formula conclusion) =>
        new Formula.Logic(hypothesis, FormulaLogicOperator.Implies, conclusion);
}
