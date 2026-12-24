using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.FiniteFields;

internal sealed class ChatterjeeSharmaTiwariQuarticRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/FiniteFields/ChatterjeeSharmaTiwariQuarticRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/chatterjeesharmatiwari2025prescribed");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Over the field of order five, the pair (0, 3) defeats the proposed quartic sufficiency.",
        H("Chatterjee–Sharma–Tiwari's quartic question"),
        Blocks(
            Describe.Lean(DescribeId.Create("quartic-prescribed-coefficients"),
                DeclarationHandle.Create(Module + ".claim"), H("The proposed sufficiency"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "The first question of §5 in arXiv:2501.04999v3 asks whether "
                        + "q^4 ≡ 1 modulo 3 and q ≡ 1 modulo 4 suffice in degree four. "
                        + "Section 4 quantifies over every a in the field of order q "
                        + "and every nonzero b in that field. It asks for inverse trace "
                        + "a/b and norm b. By Lemma 3.1 these prescribe the linear "
                        + "coefficient −a and the constant coefficient b.")),
                    Paragraph(Text(
                        "Section 1 defines 3-primitivity by multiplicative order "
                        + "(q^4 − 1)/3 and 1-normality by dimension three for the "
                        + "base-field span of x, x^q, x^(q²), and x^(q³). The claim "
                        + "uses native norm and trace in arbitrary finite fields and "
                        + "degree-four extensions."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("quartic-characteristic-five-refutation"),
                DeclarationHandle.Create(Module + ".result"), H("The counterexample over the field of order five"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Both congruences hold at q = 5. For (a,b) = (0,3), "
                        + "a root would have order 208, inverse trace zero, and norm 3. "
                        + "The native norm is the 156th power, and the native inverse "
                        + "trace is the sum of the four Frobenius conjugates of x⁻¹.")),
                    Paragraph(Text(
                        "Set z = x⁻⁴. The order and norm give order 52 and z^13 = 3. "
                        + "Then z^26 = −1, and the inverse trace reduces to "
                        + "z^5(1−z) = 1+z. Squaring and multiplying by z³ gives "
                        + "z³(1+z)² − 3(1−z)² = 0. In characteristic five the left side "
                        + "factors as (z+2)(z⁴+z²+1). Hence z = 3 or z⁶ = 1. "
                        + "Since 3⁴ = 1, both cases contradict order 52. "
                        + "The obstruction already holds before imposing 1-normality."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chatterjee-sharma-tiwari-2025-quartic"),
                    ResolutionKind.Refuted)))));
}
