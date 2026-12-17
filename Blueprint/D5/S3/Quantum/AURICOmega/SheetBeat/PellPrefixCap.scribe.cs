using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class PellPrefixCapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact coefficient update represents the normalized matrix along a finite Pell history.",
        H("A uniform positive chart cap along finite Pell histories"),
        Blocks(Describe.Lean(
            DescribeId.Create("native-cap-foldl"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellPrefixCap.native_cap_foldl"),
            H("Finite composition preserves the cap and represents the normalized payload"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Fix one rational retention 0 < c ≤ 1 with (1 − c)/(1 + c) ≤ 3743/36257. "
                + "Start with positive w, nonnegative z, and a positive chart with minus cap 137/10000. "
                + "For every finite list of chronological comoving rows, the coefficient fold represents the "
                + "matrix obtained by repeated pinching and normalized squaring. Its output has the same cap."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("native-seed-foldl"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellPrefixCap.native_seed_foldl"),
            H("The fixed Pell seed satisfies the cap along every finite history"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Under the same retention bound, start with the trace-one matrix given by the outer "
                + "product of (2, 1, 1, −2) divided by 10. Every finite list of chronological comoving "
                + "rows gives a normalized matrix represented by coefficients in the same positive chart "
                + "with minus cap 137/10000."))),
            DescribeRole.Theorem))));
}
