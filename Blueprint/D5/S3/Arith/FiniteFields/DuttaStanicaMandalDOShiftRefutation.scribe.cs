using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.FiniteFields;

internal sealed class DuttaStanicaMandalDOShiftRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/FiniteFields/DuttaStanicaMandalDOShiftRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/duttastanicamandal2026perturbations");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A Dembowski–Ostrom permutation over the field of order 64 has both shift outcomes.",
        H("The strict binary Dembowski–Ostrom permutation shift dichotomy"),
        Blocks(
            Describe.Lean(DescribeId.Create("do-shift-dichotomy"),
                DeclarationHandle.Create(Module + ".claim"), H("The fixed-scalar dichotomy"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "In arXiv:2602.21632v1, Theorem 3.8 gives the dichotomy for monomial "
                        + "permutations in characteristic two. Problem 3.15(2) asks about extensions "
                        + "to Dembowski–Ostrom polynomials and other homogeneous-like classes.")),
                    Paragraph(Text(
                        "This claim takes the permutation branch of Problem 3.15(2). Over a "
                        + "characteristic-two field of order 2^n with n positive, Equation (6) "
                        + "sums monomials of degree 2^i + 2^j over 0 ≤ i < j < n with field "
                        + "coefficients and no added linear or constant term. Theorem 3.25 "
                        + "uses this strict form with bijective evaluation to characterize "
                        + "perfect c-nonlinearity.")),
                    Paragraph(Text(
                        "For each polynomial F of that shape with bijective evaluation, and "
                        + "each fixed scalar c distinct from zero and one, the proposed "
                        + "dichotomy says that the maps x ↦ F(x+a) − cF(x) are bijective for "
                        + "every nonzero a or fail to be bijective for every nonzero a."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("do-shift-refutation"),
                DeclarationHandle.Create(Module + ".result"), H("A counterexample over the field of order 64"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Adjoin a root θ of the irreducible polynomial T^6 + T + 1 over "
                        + "the field of order two. The quotient has order 64. Set c = θ and "
                        + "F(x) = x^3 + (θ + 1)x^10 + θ^3 x^17. The degrees arise from "
                        + "the pairs (0,1), (1,3), and (0,4) in Equation (6).")),
                    Paragraph(Text(
                        "A six-bit integer gives the coefficients on the powers of θ "
                        + "in increasing degree order. The quotient interpretation preserves "
                        + "XOR addition and reduced polynomial multiplication. The value "
                        + "lists for F and the shift θ^3 + θ (code 10) each have 64 distinct "
                        + "entries. For shift one, the inputs θ^2 + θ and θ^3 (codes 6 and "
                        + "8) both give output code 52. The two nonzero shifts at the same "
                        + "scalar refute the proposed dichotomy for strict binary DO "
                        + "permutations."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("dutta-stanica-mandal-2026-do-shift-dichotomy"),
                    ResolutionKind.Refuted)))));
}
