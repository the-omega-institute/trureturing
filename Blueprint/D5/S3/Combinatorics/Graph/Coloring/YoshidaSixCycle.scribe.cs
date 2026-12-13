using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class YoshidaSixCycleDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordinary and target Ramsey numbers of the six-cycle are both eight.",
        H("Ramsey numbers of the six-cycle"),
        Blocks(Describe.Lean(
            DescribeId.Create("six-cycle-exact"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Coloring/YoshidaSixCycle.sixCycle_exact"),
            H("Exact forcing orders for the six-cycle"),
            StatementSource.FromAuthor(Disp(new Formula.Logic(
                RamseyNumber("R"), FormulaLogicOperator.And, RamseyNumber("TR")))),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "Both equalities give least positive host orders. For the target number, the " +
                    "chain uses the six links of Yoshida's Definition 1.1. Each link has its own " +
                    "monochromatic edge set. The host edge sets are pairwise disjoint, successive " +
                    "links admit ordinary subgraph embeddings, and the last link is isomorphic " +
                    "to the six-cycle.")),
                Paragraph(Text(
                    "On eight vertices, every coloring is equivalent to a catalog coloring by " +
                    "vertex relabeling and possibly swapping the two colors. The cover is checked " +
                    "by extending each smaller catalog coloring with every possible neighborhood " +
                    "of the new vertex. The chain for each final catalog entry uses nested subsets " +
                    "of the six cycle edges, independently placed in the host. Relabeling preserves " +
                    "the chain, and its terminal link supplies the ordinary monochromatic copy.")),
                Paragraph(Text(
                    "On seven vertices, color the edges inside parts of sizes five and two red, " +
                    "and all cross edges blue. A red cycle lies in one part. A blue six-cycle " +
                    "would need three vertices in each part. Restricting this coloring rules out " +
                    "every smaller positive order as well."))),
            DescribeRole.Theorem))));

    private static Formula RamseyNumber(string name) =>
        new Formula.Relation(
            new Formula.FunctionCall(FormulaIdentifier.Create(name), [new Formula.Subscript(FormulaDsl.Id("C"), D(6))]),
            FormulaRelationOperator.Equal,
            D(8));
}
