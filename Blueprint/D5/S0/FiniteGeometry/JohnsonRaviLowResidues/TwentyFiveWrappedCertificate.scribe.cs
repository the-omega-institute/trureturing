using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentyFiveWrappedCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrappedCertificate";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The numerical overlap bound combines fiber charges with horizontal and transverse limits.",
        H("Partition charges and overlap bounds for transverse wrapped edits"),
        Blocks(
            Claim("cap_edit_budget25", "The basis loss pays for both signs of edits",
                "Given four independent shifts of loss at most c, the sum of the cap-dependent fiber charges for both differences between B and its majority rounding is at most the total of the four losses. At c = 24, both sign fibers have at most 40 points and the wrapped charge agrees pointwise with the earlier rank-four profile on those occupancies. At other caps the charge is the earlier cap-dependent profile."),
            Claim("wrapped_transverse_numeric25", "The partition overlap inequality",
                "Let a and b be descending lists of positive occupancies at most 40. Let c lie between 14 and 24. Assume the mass of a exceeds that of b by 56, their joint partition charge is at most 4c, and the sum of their top-three spreads is at most 24. If h ≥ 4, k ≥ 1 and h + k ≥ 27, the horizontal cap plus the smaller of the k-shift transverse bound and the cross-fiber ordered-pair count is at most (sum(a) + sum(b) − 25)(h + k) + 625.",
                "The horizontal cap is the minimum of the per-fiber baseline and the rank bounds over all pairs of list prefixes. The transverse cap per shift subtracts the larger of c and the joint top-three spread from the total mass. The finite check uses the bounded partition generator with the wrapped charge and the shared affine breakpoint lemma with offset 625. When h + k is at least 81, the total ordered-pair bound supplies the estimate."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, params string[] paragraphs) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(System.Array.ConvertAll(paragraphs, paragraph => Paragraph(Text(paragraph)))),
            DescribeRole.Theorem);
}
