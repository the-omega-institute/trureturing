using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations;

internal sealed class TwoAxisPaidRotationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Rotations/TwoAxisPaidRotation.";
    private static readonly LibraryNoteRef Hamada =
        LibraryNoteRef.Create("D5/L/LieTheory/hamada2014twoaxisrotations");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp one-block reachability and exact labeled second-axis costs.",
        H("Exact second-axis rotation costs"),
        Blocks(
            Describe.Lean(DescribeId.Create("labeled-word"),
                DeclarationHandle.Create(Prefix + "IsLabeledAxisWord"),
                H("Axis labels on a word"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each letter carries a Boolean label. False assigns it to the first circle A "
                    + "and true assigns it to the second circle B. The product composes the maps "
                    + "after dropping the labels. The count uses the chosen labels, including "
                    + "for identities and maps belonging to both circles."))), DescribeRole.Definition),
            RotationCount("sharp-aba-cap", "aba_iff", "The sharp one-block cap",
                "For unit nonparallel axes a and b, put d = ⟨a,b⟩. A proper rotation R "
                + "has an ABA factorization precisely when ⟨a,Ra⟩ ≥ 2d² − 1, "
                + "equivalently when its colatitude β is at most 2δ for δ = arccos |d|. "
                + "This is the at-most-one-B case of Hamada, arXiv:1401.0153v2, Lemma 6 "
                + "equation (48) in SO(3), using Theorem 2 coordinates and identity padding. "
                + "The local proof uses prescribed_axis_word with the three slots A, B, A "
                + "and the acute representative of b. Its folded latitude band is [0,2δ]. "
                + "Once the image of a agrees with Ra, the remaining proper rotation fixes a "
                + "and can occupy the rightmost A slot."),
            RotationCount("exact-second-axis-count", "second_axis_count",
                "Minimum number of second-axis rotations",
                "For unit nonparallel axes a and b and a proper rotation R, let "
                + "δ = arccos |⟨a,b⟩| and β = arccos ⟨a,Ra⟩. Every labeled word for R "
                + "has at least n = ⌈β/(2δ)⌉ B letters. An attaining word has exactly "
                + "n B letters and n + 1 A slots, with identities allowed. "
                + "Hamada, arXiv:1401.0153v2, Lemma 6 equation (48), gives the minimum "
                + "odd A-endpoint alternating length 2n + 1 in SO(3). Theorem 2 supplies "
                + "the rotation coordinates with β the displacement angle of a. To adapt "
                + "the comparison to arbitrary labeled words, retain each B letter, merge "
                + "all A factors in each gap, and insert A identities in empty gaps. A word "
                + "with m B labels thus has an alternating representation of length 2m + 1. "
                + "Conversely such an alternating word has m B labels. "
                + "In the formal proof each B step adds at most 2δ to the colatitude, "
                + "while A steps preserve it. The prescribed alternating slots have folded "
                + "band [0,min(π,2nδ)] by prescribed_axis_word. Extract their ordered product "
                + "and merge its rightmost A factor with the residual fixing a to attain exact "
                + "operator equality. A target fixing a costs zero, and a target sending a "
                + "to −a costs ⌈π/(2δ)⌉. The cost is the second-axis count in the continuous "
                + "axis-circle model of Quantum Geometry §16.3."))));

    private static DocumentBlock RotationCount(string id, string declaration, string title,
        string prose) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Hamada),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
