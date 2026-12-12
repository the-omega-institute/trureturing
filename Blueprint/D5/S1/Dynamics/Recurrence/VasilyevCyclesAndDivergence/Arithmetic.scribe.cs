using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence;

internal sealed class VasilyevQuestion73ArithmeticDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Arithmetic";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/vasilyev2026upordown");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ceiling-step bounds and an upper convergent give return intervals and finite rotation counts.",
        H("Return intervals and rotation counts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("vasilyev-question73-candidate-returns"),
                DeclarationHandle.Create(Module + ".candidate_returns"),
                H("Return after the two runs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Put λ = 3/2 and δ = 1 − λʳ/2ˢ. If r is at least four and 0 < δ ≤ 10⁻⁶, each positive"
                        + " integer in the closed interval [(27/25)/δ, (109/100)/δ] that is indivisible by 16"
                        + " returns after r up steps followed by s down steps.")),
                    Paragraph(Text(
                        "An even up input loses one factor of two. Among the first four inputs there is"
                        + " therefore an odd one, giving a normalized rounding contribution of at least 8/81. The"
                        + " upper rounding bound and the exact down-iterate interval then give the return."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("vasilyev-question73-exists-upperconvergent"),
                DeclarationHandle.Create(Module + ".exists_upperConvergent"),
                H("Large upper convergents"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every natural threshold N there are positive lengths r ≥ N and s, and integers u"
                        + " and v with ur + vs = 1. With α = log(3/2)/log 2, the signed error satisfies 0 < s − rα"
                        + " ≤ 1/r. The ratio α is irrational by the incompatibility of positive powers of 3 with"
                        + " powers of 2.")),
                    Paragraph(Text(
                        "Use odd-indexed convergents, for which the continued-fraction error has the required"
                        + " sign. The denominator bound supplies arbitrarily large r, and the continuant"
                        + " determinant supplies the Bézout identity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("vasilyev-question73-card-translated-rotation-window"),
                DeclarationHandle.Create(Module + ".card_translated_rotation_window"),
                H("Counting hits in a translated interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For integers r and s with s > 0 and a Bézout identity, put E = sθ − r ≥ 0. Count"
                        + " integers 0 ≤ k < s for which some integer m has m − kθ in the closed real interval"
                        + " [l,h], where l ≤ h.")),
                    Paragraph(Text(
                        "Choose one such m at each hit. The integer sm − rk lies in [sl, sh + sE]. Equality of"
                        + " two codes forces s to divide the difference of the indices by the Bézout identity."
                        + " Since both indices lie in [0,s), the code is injective, so the number of hits is at"
                        + " most s(h − l) + sE + 1."))),
                DescribeRole.Theorem))));
}
