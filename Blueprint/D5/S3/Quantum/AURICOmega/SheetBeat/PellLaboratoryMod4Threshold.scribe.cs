using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class PellLaboratoryMod4ThresholdDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A root at two modulo four excludes exact threshold equality for every nonempty word in the fixed Pell laboratory.",
        H("A modulo-four obstruction to finite Pell threshold equality"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("has-hit-at-mod4-root"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryMod4Threshold.has_hit_at_mod4_root"),
                H("Claim of an exact Pell threshold hit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The seed is wwᵀ/10 with w = (2, 1, 1, −2)ᵀ. A nonempty chronological word uses the 64 native addresses, one retention c in [0, 1], and the fixed laboratory Bell reader. The claim asks for squared score 196/25 and a primitive integer polynomial Q with irreducible rational image. Q vanishes at x = (1 − c)/2 over the reals and at 2 modulo 4."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("no-hit-at-mod4-root"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryMod4Threshold.no_hit_at_mod4_root"),
                H("The finite threshold hit is excluded"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A putative hit gives a final side row and an integral comparison polynomial H vanishing at x. If x is zero, primitive divisibility forces Q to divide X, contrary to its root at 2 modulo 4.")),
                    Paragraph(Text("For nonzero x the zero-input invariant gives H = X·G, so G vanishes at x and Q divides G. The modulo-eight calculation gives H(2) = 4 modulo 8. Cancellation forces G(2) = 2 modulo 4, while divisibility by Q forces G(2) = 0 modulo 4.")),
                    Paragraph(Text("The result covers every positive finite word length under the polynomial hypotheses. Equality outside these hypotheses and attainment at the global crossing remain open."))),
                DescribeRole.Theorem))));
}
