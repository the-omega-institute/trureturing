using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations;

internal sealed class TwoAxisUniformRotationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Rotations/TwoAxisUniformRotation.";
    private static readonly LibraryNoteRef Hamada =
        LibraryNoteRef.Create("D5/L/LieTheory/hamada2014twoaxisrotations");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact alternating schedules and sharp uniform length for two rotation circles.",
        H("Exact schedules and uniform rotation length"),
        Blocks(
            Describe.Lean(DescribeId.Create("achieves"),
                DeclarationHandle.Create(Prefix + "Achieves"),
                H("Chronological axis slots"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each factor belongs to the circle of its assigned axis. "
                    + "The first chronological slot is the rightmost factor in the operator "
                    + "product. Each slot allows the identity."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("alternating-axes"),
                DeclarationHandle.Create(Prefix + "alternatingAxes"),
                H("Alternating schedule"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With starting axis a and second axis b, the schedule "
                    + "of n changes alternates a and b in n + 1 slots."))), DescribeRole.Definition),
            Result("alternating-schedule", "alternating_schedule_iff", "Exact prescribed schedule",
                "Let a and b be unit axes with separation d ≤ π/2. A proper rotation R "
                + "fits the empty schedule exactly when it is the identity and fits the single "
                + "a slot exactly when it fixes a. For two slots a, b, it fits exactly when "
                + "angle(b, Ra) = d. For n + 1 slots with n ≥ 2, it fits exactly when "
                + "angle(y, Ra) ≤ nd, where y is the last chronological axis. Interchanging "
                + "a and b gives the other starting label. Hamada's Theorem 2 and Lemma 6, "
                + "equations (48) and (49), give the corresponding odd and even minimum counts "
                + "in rotation coordinates, with identity pairs padding each endpoint parity. "
                + "The local proof applies prescribed_axis_word to one zero link and n copies "
                + "of d. Once a product maps a to Ra, the remaining proper rotation fixes a "
                + "and is absorbed by the rightmost factor."),
            Result("sharp-uniform-length", "uniform_word_length", "Sharp uniform length",
                "Let a and b be unit axes with 0 < d = angle(a, b) ≤ π/2 and let "
                + "N = ⌈π/d⌉. Every proper rotation has a labeled word of length at most "
                + "N + 1. Some proper rotation has no labeled word of length at most N. "
                + "This is Lowenthal's uniform generation bound, restated in Hamada's "
                + "Theorem 1 and proved in Appendix F, equation (70) and the following "
                + "witness cases (PDF page 16). Locally the upper bound follows from the "
                + "prescribed schedule since Nd ≥ π. Consecutive equal labels combine "
                + "inside their circle. For odd N a half-turn about a line perpendicular to "
                + "both axes negates each axis. For even N a half-turn about the line "
                + "of a − b takes a to −b and b to −a. The endpoint angles π and π − d "
                + "exclude every shorter schedule using (N − 1)d < π and parity. "
                + "The witnesses also exclude the empty word. This gives the uniform "
                + "equal-cost count in the continuous axis-circle model of §16.3."))));

    private static DocumentBlock Result(string id, string declaration, string title,
        string prose) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Hamada),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
