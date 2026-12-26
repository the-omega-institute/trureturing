using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPUnsaturatedFlagTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Colored unsaturated flat face transport", H("Literal persistent-color and finite flag bounds"), Blocks(
            Describe.Lean(DescribeId.Create("actual-flag-stable-block"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPUnsaturatedFlagTransport.actual_flag_stable_block"),
                H("Stable flags preserve a literal truncation component color"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The marked flag update transfers the retained original edge flag and replaces the incoming wide edge with its opposite outgoing wide edge under the unsaturated input condition. On every nonempty count-stable block of the actual colored face-permutation run, one vertex color is never crossed; its protected truncation-component root stays constant over that block, using the literal checked path data. The interpretation for an actual lifted boundary component and the developed flat geometric switch is separate written mathematics."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-flag-run-length-bound"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPUnsaturatedFlagTransport.actual_flag_run_length_bound"),
                H("Conditional finite run length from the persistent-color bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If every color-avoiding block of the actual finite unsaturated flag run has at most B switches, its total length is at most 2B+3. The hypotheses encode the literal face moves and the exact zero incoming-wide flag condition. The hyperbolic angular estimate furnishing such a bound, and the infinite-cover completeness and descent consequence, remain separate written proofs, not asserted as native here."))), DescribeRole.Theorem))));
}
