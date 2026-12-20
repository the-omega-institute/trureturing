using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra;

internal sealed class RegularParameterPowersDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CommutativeAlgebra/RegularParameterPowers.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Self-injectivity passes from an Artinian quotient by a regular parameter to its positive powers.",
        H("Quotients by powers of a regular parameter"),
        Blocks(Describe.Lean(DescribeId.Create("injective-quotient-span-pow"),
            DeclarationHandle.Create(Owner + "injective_quotient_span_pow"),
            H("Self-injectivity modulo positive powers"), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text(
                    "Let R be a commutative Noetherian local ring with maximal ideal m, " +
                    "and let t belong to m with multiplication by t injective on R. If " +
                    "R/(t) is Artinian and injective as a module over itself, then " +
                    "R/(t^n) is injective as a module over itself for every n ≥ 1. " +
                    "Both quotients are by principal ideals.")),
                Paragraph(Text(
                    "Since R/(t) is Artinian, some power m^k lies in (t). Raising the " +
                    "inclusion to the nth power gives m^(kn) inside (t^n). The maximal " +
                    "ideal of R/(t^n) is the image of m and is nilpotent, so this " +
                    "Noetherian local quotient is Artinian.")),
                Paragraph(Text(
                    "A representative x of a socle element modulo t^n satisfies " +
                    "tx ∈ (t^n). Cancelling t gives x = t^(n−1)y for some y in R. " +
                    "For each a in m, cancelling t^(n−1) gives " +
                    "a t^(n−1)y ∈ (t^n) precisely when ay ∈ (t), so y represents " +
                    "a socle element of R/(t). Also, t^(n−1)y lies in (t^n) precisely " +
                    "when y lies in (t). Thus y represents a nonzero class whenever " +
                    "the original socle class is nonzero.")),
                Paragraph(Text(
                    "Apply the Artinian local socle criterion in R/(t) to express every " +
                    "socle class as a scalar multiple of a chosen nonzero socle class. " +
                    "Take a representative in R of the scalar and reduce it modulo t^n. " +
                    "Multiplying the relation by t^(n−1) gives the required scalar " +
                    "multiple modulo t^n. The socle criterion in R/(t^n) then gives " +
                    "self-injectivity."))),
            DescribeRole.Theorem),
            new DocumentBlock.Section(H("Use in Question 2.18"),
                Blocks(Paragraph(Text(
                    "Question 2.18 of Cummings and Da Silva asks when equal-radical " +
                    "coefficient ideals agree in a geometric vertex decomposition. " +
                    "The power-quotient theorem supplies the self-injective quotients " +
                    "needed for the proposed lifting along the regular Rees parameter. " +
                    "<https://arxiv.org/html/2612.22507v1#S2.E18>")))))));
}
