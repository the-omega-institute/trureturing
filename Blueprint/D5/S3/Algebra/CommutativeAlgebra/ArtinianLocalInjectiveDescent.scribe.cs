using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra;

internal sealed class ArtinianLocalInjectiveDescentDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CommutativeAlgebra/ArtinianLocalInjectiveDescent.";
    private static readonly LibraryNoteRef StacksSource =
        LibraryNoteRef.Create("D5/L/Algebra/stacks2026flatlocalgorenstein");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Descent of self-injectivity with a field closed fiber.",
        H("Self-injectivity under faithfully flat descent"),
        Blocks(Describe.Lean(DescribeId.Create("injective-of-faithfully-flat"),
            DeclarationHandle.Create(Owner + "injective_of_faithfullyFlat"),
            H("Descent for Artinian local rings"), StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(StacksSource), Blocks(
                Paragraph(Text(
                    "Let R and A be commutative local rings, with A an Artinian ring and a " +
                    "faithfully flat R-algebra. Suppose the extension of the maximal ideal of R " +
                    "equals the maximal ideal of A. If A is injective as an A-module, then R " +
                    "is injective as an R-module.")),
                Paragraph(Text(
                    "The right tensor unit equivalence identifies the base change of the regular " +
                    "R-module with the regular A-module, so the base change is Artinian over A. " +
                    "Faithfully flat descent of Artinianness gives that R is Artinian. " +
                    "Take a nonzero element h and an arbitrary element z in the socle of R. " +
                    "The images of the elements of the maximal ideal of R annihilate the " +
                    "images of h and z. Hence the extended ideal, which is the maximal ideal " +
                    "of A, annihilates both images. Faithful flatness gives injectivity of the " +
                    "algebra map, so the image of h is nonzero. By the Artinian local socle " +
                    "criterion in A, the image of z belongs to the principal ideal generated " +
                    "by the image of h. This is the extension of the ideal Rh. Faithfully flat " +
                    "contraction gives z in Rh. Applying the same criterion in R gives " +
                    "self-injectivity."))), DescribeRole.Theorem),
            new DocumentBlock.Section(H("Hypothesis boundaries"), Blocks(
                Paragraph(Text(
                    "Locality gives the maximal ideals in the statement. The assumed Artinianness " +
                    "of A and the descended Artinianness of R allow the self-injectivity " +
                    "criterion on both rings. The equality of " +
                    "maximal ideals makes the closed fiber a field and is used to lift socle " +
                    "membership in this proof.")),
                Paragraph(Text(
                    "Over a field k, let R be k[x,y]/(x,y)^2. Its socle has k-basis x,y and x " +
                    "generates only kx. The residue map from R to k preserves the required " +
                    "equality of extended maximal ideals and has self-injective target, but " +
                    "it is not faithfully flat and R is not self-injective. The identity map " +
                    "on the same R meets the algebra and ideal hypotheses, so omitting " +
                    "self-injectivity of the target also fails. These examples are mathematical " +
                    "comparisons given without Lean replay.")))),
            new DocumentBlock.Section(H("Comparison with Gorenstein descent"), Blocks(
                Paragraph(Text(
                    "Stacks Lemma 47.21.9 assumes a flat local homomorphism of Noetherian " +
                    "local rings. It characterizes Gorensteinness of the target by " +
                    "Gorensteinness of the base and closed fiber. In the hypotheses above, " +
                    "the maximal-ideal equality makes the homomorphism local, the Artinian " +
                    "rings are Noetherian, and the field closed fiber is Gorenstein. The " +
                    "general theorem also allows Gorenstein closed fibers that are not fields. " +
                    "For commutative Artinian local rings, Gorensteinness is equivalent to " +
                    "self-injectivity of the regular module. " +
                    "<https://stacks.math.columbia.edu/tag/0BJL>")))),
            new DocumentBlock.Section(H("Application to localization"), Blocks(
                Paragraph(Text(
                    "For a map of localizations at prime ideals, an Artinian self-injective target suffices " +
                    "to deduce self-injectivity of the source once faithful flatness and the " +
                    "maximal-ideal extension equality have been established for that map.")))))));
}
