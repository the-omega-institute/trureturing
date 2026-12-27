using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKSharedRootDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKSharedRoot";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The shared SK contraction reaches the restoration point by bounded one-bit steps.",
        H("A contraction inside the single control graph"),
        Blocks(
            Paragraph(Text("At control label 129 the five registers have the selected "
                + "redex layout. The two scans distinguish their callers using register "
                + "three. The pending markers in register four count all remaining "
                + "annotation trees as a group.")),
            Paragraph(Text("For K the argument and both annotations are cleared. For S "
                + "the first argument is copied into two destinations. The retained copy "
                + "is read again before the final argument. The last transfer puts the "
                + "rewritten stream and its original surroundings in register zero.")),
            Describe.Lean(
                DescribeId.Create("segment"),
                DeclarationHandle.Create($"{Module}.segment"),
                H("Progress and space through the shared contraction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every complete redex reaches control label 266 "
                    + "in one fewer instruction than the separate contraction controller. "
                    + "At that point all the auxiliary registers are empty. Each earlier "
                    + "instruction has a successor, and the length of each register is "
                    + "bounded by its initial length plus the steps so far."))),
                DescribeRole.Theorem))));
}
