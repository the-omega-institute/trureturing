using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra.GeometricVertexDecomposition;

internal sealed class CummingsDaSilva218Document : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/CummingsDaSilva218.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/cummingsdasilva2026substitution");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two coefficient ideals agree in the equal-radical case of the modified substitution recursion.",
        H("Cummings and Da Silva, Question 2.18"),
        Blocks(Describe.Lean(DescribeId.Create("cummings-da-silva-question-2-18"),
            DeclarationHandle.Create(Owner + "result"),
            H("Equality of the coefficient ideals"), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "Work over an arbitrary field in a finite set of variables, and choose a distinguished " +
                    "variable y. Let I be unmixed and use a y-compatible Gröbner basis to form C and N in " +
                    "the original ring. Suppose the y-degree initial ideal is C ∩ (N + (yᵈ)) for d > 0 " +
                    "and C and N have equal radicals.")),
                Paragraph(Text(
                    "Delete condition (ii) of Definition 2.13, retaining unmixedness at recursive nodes. " +
                    "Require either that both original-ring ideals satisfy this recursion or that both " +
                    "contractions to the remaining-variable ring satisfy it. In either case C = N in " +
                    "the original ring.")),
                Paragraph(Text(
                    "The recursion handles zero, unit, and variable-power ideals. At a decomposition, " +
                    "the initial quotient localized at a minimal prime agrees with a polynomial or " +
                    "truncated polynomial branch. Self-injectivity passes through these branches, and the " +
                    "dimension of each minimal component gives incidence with the special Rees fiber. " +
                    "Inverting the regular parameter and descending across the Laurent extension " +
                    "transfers self-injectivity to the original quotient at its minimal primes.")),
                Paragraph(Text(
                    "In the ambient reading, polynomial descent supplies self-injectivity and unmixedness " +
                    "for the coefficient quotient. The contraction reading supplies them directly. " +
                    "The Artinian local socle criterion then gives the simple socles used in the " +
                    "degree-initial coefficient equality theorem."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("cummings-da-silva-2026-question-2-18"),
                ResolutionKind.Proved)))));
}
