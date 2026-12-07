using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.CayleyTables;

internal sealed class ChernevCayleyOrder25Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25";
    private static readonly LibraryNoteRef Chernev =
        LibraryNoteRef.Create("D5/L/FiniteGroups/chernevchernev2026cayleyfill");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three entries are necessary and sufficient to identify a group of order 25.",
        H("The smallest identifying Cayley-table filling at order 25"),
        Blocks(
            Describe.Lean(DescribeId.Create("chernev-identifying-filling-number"),
                DeclarationHandle.Create(Module + ".a"),
                H("Minimum size of an identifying filling"),
                StatementSource.FromAuthor(Disp(MinimumDefinition())),
                AssessedProvenance.FromLiterature(Chernev),
                Blocks(Paragraph(Text(
                    "A filling is a partial function from ordered pairs of n shared labels to those labels. "
                    + "A group realizes it if some bijection from the labels to the whole group preserves every "
                    + "specified product. The convention prescribes no identity label. An identifying filling has at "
                    + "least one realization and any two realizing groups are isomorphic. The size is the number "
                    + "of specified cells. The displayed infimum is a natural-number minimum when the set is nonempty."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("chernev-order-twenty-five"),
                DeclarationHandle.Create(Module + ".a_order25"),
                H("Exact value at order 25"),
                StatementSource.FromAuthor(Disp(Equal(Call("a", D(2, 5)), D(3)))),
                AssessedProvenance.FromRepo(Chernev),
                Blocks(
                    Paragraph(Text(
                        "The products 1·1 = 2, 2·2 = 4 and 4·2 = 6 label the exponents 1, 2, 4 and 6 "
                        + "in the cyclic group. In any realization the element with label 6 is the sixth "
                        + "power of the element with label 1. The labels differ, so the fifth power is "
                        + "nonidentity and the element has order 25.")),
                    Paragraph(Text(
                        "For the lower bound, two cells induce an equality relation on their six slots. "
                        + "The finite table gives each pattern either assignments in both order-25 models "
                        + "or a linear combination forcing a collision. The certificate check proves complete "
                        + "pattern coverage. Partial injective assignments extend to full bijections, so every "
                        + "realizable filling with at most two cells occurs in both nonisomorphic groups.")),
                    Paragraph(Text(
                        "For every prime p at least five, the same transfer argument excludes identifying "
                        + "fillings of at most two cells at order p squared. For p above five the certificate "
                        + "uses integer assignments of span at most six and preserves distinct labels upon "
                        + "reduction modulo p and p squared."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chernev-chernev-2026-cayley-order-25"), ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(F.Id(name), [.. args]);

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula MinimumDefinition()
    {
        var n = F.Id("n");
        var k = F.Id("k");
        var filling = F.Id("P");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var hasSize = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("P"),
            Call("Filling", n), new Formula.Logic(Call("Identifies", filling),
                FormulaLogicOperator.And, Equal(Call("size", filling), k)));
        var sizes = Seq(OpenBrace, k, Sp, InMacro, Sp, nat, Sp, Mid, Sp, Open, hasSize, Close, CloseBrace);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), nat,
            Equal(Call("a", n), Call("sInf", sizes)));
    }
}
