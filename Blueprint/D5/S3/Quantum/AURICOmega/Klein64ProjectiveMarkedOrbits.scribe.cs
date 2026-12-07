using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class Klein64ProjectiveMarkedOrbitsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Klein64ProjectiveMarkedOrbits.";
    private const string Source =
        "https://github.com/the-omega-institute/trureturing-books/blob/b3ae686bb24250e13e96335db262bdf6eb679ced"
        + "/books/quantum-geometry/en/ch39-s41-octarcon-klein64-master-blueprint-and-holographic-dissector.md"
        + "#thm-ch39-klein64-marked-conjugacy";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cardinalities of the projective simultaneous-conjugacy quotients "
        + "of native marked Klein pairs.",
        H("Projective marked Klein64 conjugacy classes"),
        Blocks(
            Paragraph(Text(
                "The marking orders the odd vertical gate A and the even horizontal gate B. "
                + "Their factors are signed Hurwitz units acting on real unit quaternions. "
                + "A change of frame uses a single native gate to conjugate both members of the "
                + "pair. The Boolean parameter is false for orientation-preserving frames "
                + "and true for the full group. The count statements formalize the corresponding "
                + "columns in §39.11.2 of the book. " + Source)),
            Describe.Lean(
                DescribeId.Create("projective-marked-orbit-count"),
                DeclarationHandle.Create(Module + "projective_marked_orbit_count"),
                H("Projective marked orbits"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The projective relation allows the marked word to act as either the "
                        + "identity or its global negative. Each generator is identified with "
                        + "its own global negative. There are 14 classes under even frames "
                        + "and 11 under all native frames.")),
                    Paragraph(Text(
                        "Normalization leaves two projective labels whose quaternion products "
                        + "agree up to sign. Even frames simultaneously conjugate the labels, "
                        + "and odd frames also invert the horizontal label. The finite certificate "
                        + "checks these actions on all compatible pairs and exhibits a move "
                        + "from each pair to the representative of its key."))),
                DescribeRole.Theorem))));
}
