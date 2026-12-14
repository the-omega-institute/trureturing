using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class PellLaboratoryDyadicThresholdDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two modulo-eight residue roots exclude the exact threshold for every nonempty Pell gate word.",
        H("A dyadic obstruction to finite Pell threshold equality"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("has-hit-at-mod8-root"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicThreshold.has_hit_at_mod8_root"),
                H("Claim of a Pell threshold hit in the specified residue classes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The claim asks for a nonempty finite word on the fixed 64 native addresses at a shared retention c in [0, 1] whose squared Bell score equals 196/25. It requires a primitive integer polynomial with irreducible rational image, a real root at (1 − c)/2, and a root at 2 or 6 modulo 8."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("no-hit-at-mod8-root"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicThreshold.no_hit_at_mod8_root"),
                H("The nonempty finite threshold hit is excluded"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The reachable terminal reader either has magnitude at most two or is a signed matching Bell reader with a side row. At a threshold hit the first bound gives a contradiction. The matching case fixes the vanishing sign using the real block inequalities.")),
                    Paragraph(Text("Cancel the positive scale over the reals and use primitive divisibility to pass the root to the integer comparison polynomial. The closed residue computation gives value four modulo eight at both allowed roots for every final side row. The contradiction applies at every positive finite length."))),
                DescribeRole.Theorem))));
}
