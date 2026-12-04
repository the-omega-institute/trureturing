using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerTilings;

internal sealed class DigitDeletionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerTilings/DigitDeletion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting an unused digit depth.",
        H("Deleting an unused digit depth"),
        Blocks(
            Describe.Lean(DescribeId.Create("indep-num-eq-card-mul"), DeclarationHandle.Create(Module + ".indepNum_eq_card_mul"),
                H("Indepnum eq card mul"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the equal-label slices induce one graph and every edge projects to an edge of that graph, the original independence number is the label count times the reduced independence number."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("common-prefix-length-eq-iff"), DeclarationHandle.Create(Module + ".commonPrefixLength_eq_iff"),
                H("Commonprefixlength eq iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A common prefix has length d exactly when the words agree below d and either d is the full length or they differ at d."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("common-prefix-length-comm"), DeclarationHandle.Create(Module + ".commonPrefixLength_comm"),
                H("Commonprefixlength comm"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Swapping two words leaves their common prefix length unchanged."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("common-prefix-length-eq-restore-depth-iff"), DeclarationHandle.Create(Module + ".commonPrefixLength_eq_restoreDepth_iff"),
                H("Commonprefixlength eq restoredepth iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Restoring the depth index across a deleted coordinate identifies every surviving old prefix length with its reduced length."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("common-prefix-length-remove-nth"), DeclarationHandle.Create(Module + ".commonPrefixLength_removeNth"),
                H("Commonprefixlength removenth"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The original common-prefix length is recovered from the reduced words and the two deleted digits. If the reduced prefix length is less than the deleted index or the deleted digits agree, restore the reduced depth (leaving it unchanged below the index and adding one otherwise). In the remaining case the original prefix length is the deleted index."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("adj-delete-digit-iff"), DeclarationHandle.Create(Module + ".adj_deleteDigit_iff"),
                H("Adj deletedigit iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When no forbidden edge uses the deleted depth, adjacency is equivalent to reduced adjacency together with agreement on the deleted digit or a disagreement before that digit."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("indep-num-delete-digit"), DeclarationHandle.Create(Module + ".indepNum_deleteDigit"),
                H("Indepnum deletedigit"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finite colors and an alphabet of finite size, removing a depth forbidden for no color pair scales the independence number by the alphabet size in the original graph. Each fixed deleted digit gives a slice, and the full preimage of a reduced independent set is independent."))), DescribeRole.Theorem))));
}
