using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Riordan.Exponential;

internal sealed class HeQuestionSixTwoDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Riordan/Exponential/HeQuestionSixTwo.";
    private static readonly LibraryNoteRef Question =
        LibraryNoteRef.Create("D5/L/Algebra/he2026exponentialfiberproducts");
    private static readonly LibraryNoteRef Precursor =
        LibraryNoteRef.Create("D5/L/Algebra/he2026exponentialmultiple");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite-order classes and finite embeddings in the exponential multiple Riordan group over the complex numbers.",
        H("He’s Question 6.2"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("compression"), DeclarationHandle.Create(Owner + "compression"),
                H("Generalized Riordan compression"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Question),
                Blocks(Paragraph(Text(
                    "For residue r, keep rows and columns indexed by ℓn+r. The block uses the weight (ℓn+r)! and carries its own multiplier and the common substitution. The block product agrees with the ordinary finite matrix product."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("question-six-two"), DeclarationHandle.Create(Owner + "question6_2"),
                H("Conjugacy, compression and finite embeddings"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Question, Precursor),
                Blocks(
                    Paragraph(Text(
                        "He poses the question for ℓ ≥ 2 over the complex numbers. The Lean theorem holds for every positive ℓ, including ℓ = 1. The group consists of the actual exponential matrices given by the cyclic generating columns of equation (22).")),
                    Paragraph(Text(
                        "For every finite subgroup, a single group element with trivial parameter tuple conjugates all its matrices to diagonal form. If D has common substitution slope ω and multiplier constant cᵣ in residue r, its diagonal representative has entry cᵣωⁿ at index ℓn+r and zero off the diagonal.")),
                    Paragraph(Text(
                        "Each finite-order conjugacy class has exactly one diagonal parameter tuple. Its entries are complex roots of unity, and the order of the matrix is the least common multiple of their orders. A diagonal tuple has finite order exactly when every entry does. The tuple keeps the multiplier constant for every residue, with repetitions.")),
                    Paragraph(Text(
                        "A family of finite-order classes of the generalized Riordan compression groups lifts to a finite-order class of the multiple group exactly when all the block slopes agree. Each block supplies its own multiplier constant. The statement concerns conjugacy classes. Interleaving the given matrices themselves requires agreement of their full substitutions in the fiber product.")),
                    Paragraph(Text(
                        "A finite group embeds exactly when it is abelian and its generator rank is at most ℓ+1. The averaging construction gives a faithful complex-unit parameter representation of an embedded finite group. The finite-group rank criterion supplies the converse."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("he-2026-exponential-multiple-riordan-question-6-2"),
                    ResolutionKind.Proved))),
        []));
}
