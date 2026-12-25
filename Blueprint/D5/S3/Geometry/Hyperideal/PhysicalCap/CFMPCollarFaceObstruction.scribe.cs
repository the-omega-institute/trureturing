using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPCollarFaceObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual face transport obstruction for the two genuine collars",
        H("Actual face transport obstruction for the two genuine collars"), Blocks(
            Describe.Lean(DescribeId.Create("actual-singleton-wide-face-transport"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPCollarFaceObstruction.actual_singleton_wide_face_transport"),
                H("A matched non-H singleton preserves the actual wide occurrence and raw parameters"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The protected physical wide packet and the actual face-edge correspondence are read in compatible slot order. When a face matching preserves all three raw lengths, the unmatched singleton cannot be transported to one of the two equal narrow slots. Both the singleton wide role and the repeated raw parameter are therefore preserved."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-noh-face-excludes-narrow"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPCollarFaceObstruction.actual_noH_face_excludes_narrow"),
                H("A face missing raw value twenty-eight cannot match the narrow family"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every actual face of the physically narrow-selected packet contains a slot of raw length twenty-eight by the protected actual face table. A wide-family face without that raw value has no complete face-edge match, including repeated-value coincidences of the target."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-wide-collar-face-separation"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPCollarFaceObstruction.actual_wide_collar_face_separation"),
                H("Above raw six the narrow collar coordinate cannot equal its wide singleton"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual wide-family Gram-zero equation implies a strict gap between its boundary coordinate and any selected raw value at least six. The gap persists throughout a collar of width one tenth."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-narrow-collar-face-separation"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPCollarFaceObstruction.actual_narrow_collar_face_separation"),
                H("The actual narrow-family boundary coordinate is greater than eight"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The other protected actual Gram factorization bounds all repeated narrow-family coordinates beyond the first boundary. The complete global face-compatible no-go for these two collar families follows by connected actual edge-star propagation and exact full-turn angle accounting in the separate written proof; it does not exclude other hyperideal templates or topological-cover solutions."))), DescribeRole.Theorem))));
}
