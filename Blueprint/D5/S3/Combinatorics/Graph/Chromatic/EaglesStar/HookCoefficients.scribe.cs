using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic.EaglesStar;

internal sealed class HookCoefficientsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/HookCoefficients";
    private static readonly LibraryNoteRef Eagles = LibraryNoteRef.Create("D5/L/Algebra/eagles2022hchromatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The distinguished block reduces the hook coefficient to alternating sums over subsets.",
        H("The distinguished block and the hook coefficient"),
        Blocks(
            Describe.Lean(DescribeId.Create("weightedhookcoefficient-eq-subset-sum"),
                DeclarationHandle.Create(Owner + ".weightedHookCoefficient_eq_subset_sum"),
                H("Hooks as subset sums"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles),
                Blocks(Paragraph(Text("When all ordinary blocks are singletons, fixing those singleton leaves leaves one distinguished block. Its signed refinement sum is the truncated alternating factorial Stirling sum on the remaining leaves."))),
                DescribeRole.Theorem))));
}
