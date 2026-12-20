using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra;

internal sealed class RegularParameterLocalizationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CommutativeAlgebra/RegularParameterLocalization.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Self-injectivity after inverting a regular local parameter.",
        H("Inverting a regular parameter"),
        Blocks(Describe.Lean(DescribeId.Create("injective-away"),
            DeclarationHandle.Create(Owner + "injective_away"),
            H("Self-injectivity of the localization"), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text(
                    "Let R be a commutative Noetherian local ring and let t belong to its " +
                    "maximal ideal. Suppose multiplication by t on R is injective and the " +
                    "quotient by (t) is Artinian and injective over itself. Then the " +
                    "localization of R at the powers of t is injective over itself.")),
                Paragraph(Text(
                    "For Baer’s criterion, start with a map from an ideal of the localization " +
                    "to the localization. Contract the ideal to I in R. Since I is finitely " +
                    "presented over R, the localization of Hom gives a single denominator " +
                    "whose multiplication makes the ideal map come from a map g from I to R.")),
                Paragraph(Text(
                    "Choose an Artin–Rees index k for I and (t). For every m > k, " +
                    "I intersected with (t^m) is contained in t^(m−k)I. Thus t^k g induces a " +
                    "linear map from the image of I in R/(t^m) to that quotient. The " +
                    "positive-power quotient theorem makes this map extend to R/(t^m). " +
                    "Taking a representative of the value at 1 gives multiplication by " +
                    "an element of R agreeing with t^k g modulo (t^m) on all of I.")),
                Paragraph(Text(
                    "Regularity of t allows the difference of these maps to be divided by " +
                    "t^m as an R-linear map. The class of t^k g in the cokernel of " +
                    "restriction from Hom(R,R) to Hom(I,R) therefore lies in every power " +
                    "of (t) times that cokernel. This cokernel is finite over R, so Krull " +
                    "intersection makes the class zero. Localize the resulting extension " +
                    "and divide by the two factors used to scale g and clear the " +
                    "denominator. Both are units in the localization."))),
            DescribeRole.Theorem),
            new DocumentBlock.Section(H("Use in Question 2.18"),
                Blocks(Paragraph(Text(
                    "For the proposed lifting along the regular Rees parameter in " +
                    "Cummings and Da Silva’s Question 2.18, this theorem supplies " +
                    "self-injectivity after the parameter is inverted. " +
                    "<https://arxiv.org/html/2612.22507v1#S2.E18>")))))));
}
