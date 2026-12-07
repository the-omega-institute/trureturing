using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic;

internal sealed class GerlingMultiorbitalOrbitalRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/GerlingMultiorbitalOrbitalRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/gerling2026multiorbital");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Faithful C20 actions on a 56-vertex star have equal multiorbital and unequal orbital polynomials.",
        H("The multiorbital polynomial does not determine the orbital polynomial"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Owner + ".claim"),
                H("Gerling’s converse"), StatementSource.FromAuthor(F.Disp(Converse())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The finite group G is common to the two actions. For any natural numbers n and m, "
                    + "the inputs are finite simple graphs with vertex sets Fin n and Fin m, together with homomorphisms "
                    + "from G to their adjacency-preserving permutations. Faithfulness means that each homomorphism is injective. "
                    + "Both invariant equalities are in the rational polynomial ring in x and y.")),
                    Paragraph(Text("Definition 3.8 averages the cycle-quotient polynomials over the elements of each subgroup. "
                        + "The orbital polynomial uses the full group. The multiorbital polynomial sums the subgroup averages, "
                        + "including those of the trivial subgroup and the full group."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Owner + ".result"),
                H("Two faithful actions on a 56-vertex star"),
                StatementSource.FromAuthor(F.Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For both actions the star has one fixed center and 55 leaves. A generator rotates "
                        + "disjoint leaf blocks of sizes 1, 2, 4, 5, 10 and 20. The first action has multiplicities "
                        + "(6, 2, 5, 3, 1, 0), and the second has (0, 15, 0, 1, 0, 1). Both permutations "
                        + "have order 20. The generator has seven fixed vertices in the first action and one in the "
                        + "second, so the actions admit no equivariant graph isomorphism.")),
                    Paragraph(Text("At element orders 1, 2, 4, 5, 10 and 20, the two leaf-cycle counts are "
                        + "(55, 45, 33, 35, 25, 17) and (55, 45, 25, 35, 33, 17). Each quotient is a "
                        + "loopless star with one leaf per leaf cycle. If there are m leaf cycles, the polynomial is "
                        + "(x − y)x^m + y(x − 1)^m. A center colored outside the proper palette leaves x choices "
                        + "at each leaf. A proper center color leaves x − 1. Equality at all integer palettes "
                        + "with 0 ≤ y ≤ x determines the bivariate polynomial.")),
                    Paragraph(Text("There is one subgroup of each order dividing 20. When all subgroup averages "
                        + "are added, the total weights at element orders 1, 2, 4, 5, 10 and 20 are "
                        + "(21/10, 9/10, 3/5, 7/5, 3/5, 2/5). The equal weights at orders 4 and 10 "
                        + "make the two multiorbital polynomials identical. In the orbital average their weights "
                        + "are 1/10 and 1/5. At x = 2 and y = 0 the first orbital polynomial minus the second "
                        + "is −1,711,276,032.")),
                    Paragraph(Text("The result concerns the single multiorbital polynomial at G. The full "
                        + "subgroup-indexed family determines the orbital polynomials by Möbius inversion."))),
                DescribeRole.Theorem))));

    private static Formula Converse()
    {
        var g = F.Id("G");
        var n = F.Id("n");
        var m = F.Id("m");
        var a = F.Id("A");
        var b = F.Id("B");
        var naturals = F.Seq(F.Mathbb, F.Grp(F.Id("N")));
        return new Formula.BindMany(FormulaQuantifier.ForAll,
            [new(FormulaIdentifier.Create("G"), F.Id("FiniteGroup")),
             new(FormulaIdentifier.Create("n"), naturals), new(FormulaIdentifier.Create("m"), naturals),
             new(FormulaIdentifier.Create("A"), Call("GraphAction", g, n)),
             new(FormulaIdentifier.Create("B"), Call("GraphAction", g, m))],
            Implies(Call("Faithful", a), Implies(Call("Faithful", b),
                Implies(Equal(Call("multiorbital", a), Call("multiorbital", b)),
                    Equal(Call("orbital", a), Call("orbital", b))))));
    }

    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
