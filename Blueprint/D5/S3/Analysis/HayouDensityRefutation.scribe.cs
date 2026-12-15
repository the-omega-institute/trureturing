using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class HayouDensityRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/HayouDensityRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/hayou2023rhnetworks");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact centered-product separation for Hayou’s additive networks in real L².",
        H("Hayou’s multivariate density question"),
        Blocks(
            Describe.Lean(DescribeId.Create("hayou-density-network-class"),
                DeclarationHandle.Create(Module + "networkClass"),
                H("The admissible networks on the open unit cube"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Section 2.1, printed page 2, defines real Lebesgue Lᵖ, the open cube "
                        + "I_d = (0,1)^d and the fractional part ρ(t) = t − ⌊t⌋. The ambient "
                        + "space here is the whole real L²(I_d), with functions identified "
                        + "almost everywhere. Lean represents it on ℝ^d using the product "
                        + "of the restricted one-dimensional Lebesgue measures, equal to "
                        + "Lebesgue measure restricted to I_d.")),
                    Paragraph(Text(
                        "Section 3, printed page 4, allows every common finite width m ≥ 1, "
                        + "arbitrary real coefficients cᵢⱼ, and 0 < βᵢⱼ < 1 for every i and j. "
                        + "The single global balance cᵀβ = 0 is the sum of cᵢⱼβᵢⱼ over both "
                        + "indices. The output sums cᵢⱼρ(βᵢⱼ/xⱼ), first over neurons i within "
                        + "each coordinate j, then over all coordinates. The measurable "
                        + "summands are bounded in absolute value by |cᵢⱼ|, so every finite "
                        + "network defines an L² class."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hayou-density-claim"),
                DeclarationHandle.Create(Module + "densityClaim"),
                H("The proposed necessary condition"),
                StatementSource.FromAuthor(Disp(ClaimFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Section 3.1, printed page 4, asks whether classical RH implies "
                    + "density of N_d in L²(I_d) for d ≥ 2. The implication also appears "
                    + "in the introduction on printed page 1. The target is density throughout "
                    + "L²(I_d). Corollary 3 concerns the implication from density to a zero-free "
                    + "half-plane. Approximation of the constant one is a separate question "
                    + "in Sections 3–4."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hayou-density-refutation"),
                DeclarationHandle.Create(Module + "density_refuted"),
                H("A centered product is separated from every network"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("densityClaim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For each d ≥ 2 choose h(x) = (x₁ − 1/2)(x₂ − 1/2). A "
                        + "summand depending on xⱼ leaves at least one of the two centered "
                        + "factors alone in its coordinate. That factor integrates to zero, "
                        + "so ⟨h,f⟩ = 0 for every admissible network f. Each centered factor "
                        + "has integral of its square equal to 1/12. All remaining coordinates "
                        + "have measure one, giving ‖h‖₂² = 1/144.")),
                    Paragraph(Text(
                        "Thus ‖h − f‖₂² = 1/144 + ‖f‖₂². Width one, zero coefficients "
                        + "and all βᵢⱼ = 1/2 give an admissible zero network and attain "
                        + "the minimum distance 1/12. The open ball of that radius about "
                        + "h misses the class in every dimension d ≥ 2.")),
                    Paragraph(Text(
                        "The frozen theorem riemannHypothesis : RiemannHypothesis from "
                        + "D5.S3.Zeros.GRH supplies the antecedent of the proposed implication. "
                        + "Applying the universal claim at d = 2 would give density there, "
                        + "contradicting the all-dimensions separation."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hayou-2023-multivariate-density"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimFormula()
    {
        var d = F.Id("d");
        var dimension = new Formula.Relation(
            D(2), FormulaRelationOperator.LessThanOrEqual, d);
        var networkClass = new Formula.Apply(F.Id("N"), [d]);
        var dense = new Formula.Apply(Seq(Operatorname, Grp(F.Id("Dense"))), [networkClass]);
        var implication = new Formula.Logic(
            Seq(Operatorname, Grp(F.Id("RH"))), FormulaLogicOperator.Implies, dense);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("d"),
            Seq(Operatorname, Grp(F.Id("Nat"))),
            new Formula.Logic(dimension, FormulaLogicOperator.Implies, implication));
    }
}
