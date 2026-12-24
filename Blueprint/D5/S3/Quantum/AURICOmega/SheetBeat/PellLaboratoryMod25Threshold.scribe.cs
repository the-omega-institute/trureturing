using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class PellLaboratoryMod25ThresholdDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One residue root modulo 25 excludes exact threshold equality for every nonempty word in the fixed Pell laboratory.",
        H("A modulo-25 obstruction to finite Pell threshold equality"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("has-hit-at-mod25-root"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryMod25Threshold.has_hit_at_mod25_root"),
                H("Claim of a Pell threshold hit with the specified residue root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The claim asks for a nonempty finite word on the fixed 64 native addresses, all with retention c in [0, 1], whose squared Bell score equals 196/25. It requires a primitive integer polynomial with irreducible rational image, a real root at (1 − c)/2, and a residue root at 12 modulo 25."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("no-hit-at-mod25-root"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryMod25Threshold.no_hit_at_mod25_root"),
                H("The finite threshold hit is excluded in the specified residue class"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The native terminal classification yields a polynomial comparison at a final side row. Primitive divisibility transfers a putative real root to the residue comparison.")),
                    Paragraph(Text("The residue certificate follows 221 representatives up to multiplication by units. Each transition records a scaling factor and its inverse. A row squares the previous unit factor and a side read is linear in the scaled coordinates. The kernel checks all representative transitions and both possible final side reads, which are nonzero."))),
                DescribeRole.Theorem))));
}
