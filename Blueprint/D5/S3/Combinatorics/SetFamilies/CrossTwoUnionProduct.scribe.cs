using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamilies;

internal sealed class CrossTwoUnionProductDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/SetFamilies/CrossTwoUnionProduct";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sharp product bound for three cross two-union families.",
        H("Cross two-union families"), Blocks(
            Paragraph(Text(
                "The ground set is Fin n. Each family is a finite collection of subsets of Fin n. "
                + "The predicate crossTwoUnion requires every transversal union to miss at least two points. "
                + "For ground sets with fewer than two points at least one of the three families is empty. "
                + "The bound L(n) is zero in that case and is the cube of 2 to the power n minus 2 otherwise.")),
            Describe.Lean(DescribeId.Create("cross-two-union-product"),
                DeclarationHandle.Create(Gid + ".exact_product_bound"),
                H("Sharp product bound and equality"),
                StatementSource.FromAuthor(F.Disp(Statement())),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create(
                    "D5/L/SetFamilies/frankl1991multiplyintersecting")),
                Blocks(
                    Paragraph(Text(
                        "Shift each family to the right. Shifts preserve the number of members of each size and the cross-union "
                        + "hypothesis. For the shifted families, Hall's theorem supplies a matching of "
                        + "labeled occupied positions if no prefix has sufficient deficit. Moving the "
                        + "matched positions right would cover a suffix too large for the hypothesis.")),
                    Paragraph(Text(
                        "The prefix inequality bounds a finite walk whose steps are +1 on omitted "
                        + "positions and -2 on occupied positions. This gives the product estimate for "
                        + "large deficits. For small deficits, split each family by its first coordinate. "
                        + "The bounds for the resulting slices combine by induction on n.")),
                    Paragraph(Text(
                        "When n is at least two, equality supplies a member of size n-2 in each original family. The cross-union "
                        + "hypothesis forces these three members to coincide, and every member of "
                        + "each family is contained in that common set. The product of cardinalities "
                        + "then forces all three families to be its full powerset."))),
                DescribeRole.Theorem)), []));

    private static Formula Statement()
    {
        var n = F.Id("n");
        var first = F.Id("F");
        var second = F.Id("G");
        var third = F.Id("H");
        var z = F.Id("Z");
        var product = F.Seq(Card(first), F.Sp, F.Cdot, F.Sp, Card(second), F.Sp, F.Cdot, F.Sp, Card(third));
        var size = F.Seq(n, F.Sp, F.Minus, F.Sp, F.D(2));
        var bound = Call("L", n);
        var samePowerset = F.Seq(
            Card(z), F.Sp, F.Eq, F.Sp, size, F.Sp, F.Land, F.Sp,
            first, F.Sp, F.Eq, F.Sp, Call("powerset", z), F.Sp, F.Land, F.Sp,
            second, F.Sp, F.Eq, F.Sp, Call("powerset", z), F.Sp, F.Land, F.Sp,
            third, F.Sp, F.Eq, F.Sp, Call("powerset", z));
        var equality = F.Seq(product, F.Sp, F.Eq, F.Sp, bound, F.Sp, F.Iff, F.Sp,
            n, F.Sp, F.Lt, F.Sp, F.D(2), F.Sp, F.Lor, F.Sp,
            new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("Z"),
                Call("SubsetOfFin", n), samePowerset));
        var result = F.Seq(product, F.Sp, F.Le, F.Sp, bound, F.Sp, F.Land, F.Sp, F.Open, equality, F.Close);
        var hypothesis = Call("crossTwoUnion", first, second, third);
        var implication = F.Seq(F.Open, hypothesis, F.Close, F.Sp, F.Implies, F.Sp, result);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), F.Id("Nat"),
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("F"), Call("Family", n),
                new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("G"), Call("Family", n),
                    new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("H"), Call("Family", n),
                        implication))));
    }

    private static Formula Card(Formula value) => F.Seq(F.Lvert, F.Sp, value, F.Sp, F.Rvert);

    private static Formula Call(string name, params Formula[] values) =>
        new Formula.Apply(F.Id(name), [.. values]);
}
