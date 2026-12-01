using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Robin;

internal sealed class ExactRationalCutoffSeparationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/Robin/ExactRationalCutoffSeparation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact rational cutoff forms at a fixed clock have a positive quantitative logarithmic gap.",
        H("Exact rational cutoff separation"),
        Blocks(Describe.Lean(
            DescribeId.Create("cutoff-resonance-separation"),
            DeclarationHandle.Create(Gid + ".cutoff_resonance_separation"),
            H("A logarithmic gap for the exact integer labels"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let m, h, p and j be natural numbers with 0 < h < m, h < p < 3h and 0 < j. "
                    + "Set U = 2^p m^(p − h)(m + p)^h and W = j^h(m + h)^p. Then U ≠ W and "
                    + "1/max(U, W) ≤ |p log(2m/(m + h)) − h log(jm/(m + p))|. "
                    + "The powers defining U and W are natural-number powers. The lower bound "
                    + "and logarithmic expression use real division and natural logarithms.")),
                Paragraph(Text(
                    "Write A = 2m/(m + h) and C = jm/(m + p) as positive rationals. If A^p = C^h, "
                    + "divide the exponents by gcd(h, p) to get coprime H and P with H < P < 3H. "
                    + "There is then a reduced positive rational u/v with (u/v)^H = A and (u/v)^P = C. "
                    + "Eliminating m and clearing denominators gives "
                    + "(P − H)u^P + jHv^P = 2P u^(P − H)v^H. Coprimality forces v^H to divide P − H. "
                    + "If v ≥ 2 then v^H ≥ 2^H ≥ 2H > P − H. Thus v = 1, "
                    + "which is incompatible with 1 < (u/v)^H = A < 2.")),
                Paragraph(Text(
                    "The ratio U/W equals A^p/C^h, so U and W are distinct positive integers. "
                    + "For V = max(U, W) and v = min(U, W), the absolute logarithmic difference equals "
                    + "log(V/v). The inequality log(V/v) ≥ 1 − v/V and the integer gap V − v ≥ 1 "
                    + "give the stated lower bound."))),
            DescribeRole.Theorem))));
}
