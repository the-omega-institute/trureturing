using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.FractalExcitation;

internal sealed class FractalExcitationWeightBoundsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Entropy/perkovicplacke2026linearconstraints");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite-support Laurent convolution gives a lower weight bound for every preimage and a complementary upper bound for the chosen family.",
        H("Flip counts for Laurent-polynomial excitations"),
        Blocks(
            Paragraph(Text("Work over the additive monoid algebra of Z² with coefficients in ZMod 2. The q input and m output components are finitely supported signed Laurent polynomials. The columns H(Pi.single i 1) determine the linear map. Their largest max-norm exponent displacement, with a minimum of one, is the radius a. Folding the labelled support over pairs of sites gives the spatial diameter D of e.")),
            Paragraph(Text("Put n = 2ʳ and t = |supp f|. Frobenius gives the sum of the monomials at n times the exponents of f. Any two distinct translated copies of e are at spatial distance at least n − D. A single input term has output diameter at most 2a. An isolated translated copy of e has no preimage, since multiplying by the inverse translation would give a preimage of e.")),
            Describe.Lean(
                DescribeId.Create("fractal-generator"),
                DeclarationHandle.Create(Owner + "FractalGenerator"),
                H("The fractal-generator obstruction"),
                StatementSource.FromLean(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("This is Definition 2.4. The nonzero multiplier annihilates the class of e in the cokernel, while that class is nonzero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("nonzero-witness"),
                DeclarationHandle.Create(Owner + "nonzero_witness"),
                H("Both witness configurations are nonzero"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The image includes zero, and the Laurent coefficient ring is a domain."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-monomials"),
                DeclarationHandle.Create(Owner + "generator_card_ge_two"),
                H("A generator has at least two monomials"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every nonzero coefficient is one. A generator supported at a single exponent is a monomial, whose inverse would remove the cokernel obstruction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weight-bounds"),
                DeclarationHandle.Create(Owner + "remark_2_11_bounds"),
                H("The finite-preimage lower bound and constructed upper bound"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The chosen configuration is f^(n−1) • p. At each induction step it becomes a sum of t translates of the preceding configuration. Counting labelled terms before cancellation gives the upper bound wt(p)tʳ. Applying the separated-block result to the actual support of any Q in the fiber gives n ≤ D + 2a wt(Q) whenever n > D."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("syndrome-weight-upper"),
                DeclarationHandle.Create(Owner + "syndrome_weight_le"),
                H("The syndrome weight is uniformly bounded"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The syndrome is the sum of t translated copies of e. Subadditivity gives the uniform count t wt(e) even when copies overlap."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("separated-syndrome-weight"),
                DeclarationHandle.Create(Owner + "separated_syndrome_weight"),
                H("Separated translates preserve all labelled checks"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If n > D, every output coordinate belongs to at most one translated support. The weight then equals t wt(e)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("eventual-lower-bound"),
                DeclarationHandle.Create(Owner + "weight_lower_exponential"),
                H("An exponential lower bound on the entire fiber"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("As soon as n ≥ max(1, 2D), the estimate on every preimage gives n ≤ 4a wt(Q). The range includes D = 0 and allows nonzero kernel corrections."))),
                DescribeRole.Theorem))));
}
