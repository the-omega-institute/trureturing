using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CFMPSharedLengthImbalanceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Opposite angle equality can fail shared edge length",
        H("Opposite angle equality can fail shared edge length"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-opposite-angle-exact-dual-length"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSharedLengthImbalance.matched_opposite_lengths_iff"),
                H("The exact transverse obstruction to opposite length equality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With equal positive opposite angle cosines, the squared dual-length values agree precisely when one transverse antipodal pair has equal cosines. The complementary cofactor identities and the literal rational unequal-length example are also native."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-opposite-angle-literal-seam"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSharedLengthImbalance.literal_seam_owner_and_compensation"),
                H("The actual seam and the unaffected owner slots"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual face pair links cells 48 and 132. Five owner fibers each supply a third-cell slot for exact cone-budget compensation in the written geometric assembly. No impossibility of a glued realization for the same cone budgets is claimed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-regular-opposition-spanning-edges"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSharedLengthImbalance.literal_opposition_spanning_edges"),
                H("The literal opposition relation has three connected color classes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual owner ledger verifies the color types and all 22 spanning edges. The global normalized Jacobian application is written, not a formal construction of a metric."))), DescribeRole.Theorem))));
}
