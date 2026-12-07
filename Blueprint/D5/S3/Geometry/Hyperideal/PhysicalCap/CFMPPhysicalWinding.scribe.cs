using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPPhysicalWindingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact rational winding of literal physical face-row words",
        H("Strict full-turn lower bounds in true face order"), Blocks(
            Describe.Lean(DescribeId.Create("actual-face-corner-directions"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_winding_corner_checks"),
                H("Verify the real face-row direction table at exact corners"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two transverse rows refer to the actual faces containing the target edge. All 26 exact signed corner tables use rational directions rather than decimal angles."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-owner-full-turn-lower-words"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.literal_physical_prefix_angles"),
                H("Apply the winding certificate to every original owner row"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The original connected carrier's own occurrence rows are converted to face order. Each certified finite prefix strictly exceeds a full turn. The geometric full-box lifting and co-volume gluing are separate from this declaration."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-sector-cosine-attachment"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_sector_angle_lower"),
                H("Turn the rational corner tests into actual sector-angle bounds"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each certified face-row word and each choice of side lengths within its physical box, the exact integer tests imply the rational direction angle is a lower bound on the actual normalized face-row angle. The conversion preserves signs and the powers of twenty, then consumes the real corner-box theorem. The shared co-volume minimization and topological gluing remain written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-owner-prefix-sector-sum"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_owner_full_turn"),
                H("A certified physical prefix makes the full owner angle exceed a full turn"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take any occurrence row of the original 160-tetrahedron pairing. Under the physical upper-cap equality and side-box hypotheses, use one raw length per actual owner key. The finite lookup certificate gives the real corner bounds on this very prefix, and this actual prefix angle sum is strictly greater than twice pi. The omitted suffix consists only of nonnegative angles, so the full owner sum also strictly exceeds twice pi. No co-volume minimum or metric-face gluing is asserted by the Lean declaration."))), DescribeRole.Theorem))));
}
