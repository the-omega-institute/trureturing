using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchySlabGramDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Native Gram stability of weighted Cauchy factors on a bounded input slab.",
        H("Cauchy slab Gram stability"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-slab-gram"),
                DeclarationHandle.Create("D5/S3/Analytic/Fourier/CauchySlabGram.cauchy_slab_gram"),
                H("Relative Hilbert–Schmidt residual and trace-norm bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a positive width a and an error ε between 0 and 1/2. The original kernel is the reciprocal of a − i(x − y). The second uses the reciprocal of a − i(φ(x) − φ(y)) multiplied by the square root of j(x)j(y). Both vanish when the input y lies outside the closed interval [lo, hi], and the output x ranges over the full real line. The maps φ and j are measurable, with |j(x) − 1| ≤ ε and |φ(x) − φ(y) − (x − y)| ≤ ε|x − y| at every pair.")),
                    Paragraph(Text(
                        "Both kernels are square integrable on the product of the two Lebesgue lines. The squared Hilbert–Schmidt norm of the difference of the associated integral operators is bounded by (2ε/(1 − ε))² times the squared Hilbert–Schmidt norm of the original operator. The difference of their positive Gram operators is trace class. When the two factor energies agree, its trace norm is bounded by 4ε/(1 − ε) times their common energy.")),
                    Paragraph(Text(
                        "The reciprocal difference identity and the denominator lower bound give the pointwise relative error. For each input in the slab, the squared original kernel is a translated integrable Cauchy profile with the same full-line output integral. The input interval has finite measure. The pointwise bound controls the weighted kernel by this profile as well. Parseval transfers the squared error to the Hilbert–Schmidt norm. Expanding the difference of the two Grams into two products gives the trace-norm estimate by the Hilbert–Schmidt product inequality. A common scalar normalization multiplies both energies and the Gram trace-norm difference by its squared modulus."))),
                DescribeRole.Theorem))));
}
