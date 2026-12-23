using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchySlabGramDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cauchy slab Gram stability under nonincreasing factor energy.",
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
                        "Fix a positive width a and an error ε < 1. The original kernel is the reciprocal of a − i(x − y). The second uses the reciprocal of a − i(φ(x) − φ(y)) multiplied by the square root of j(x)j(y). Both vanish when the input y lies outside the closed interval [lo, hi], and the output x ranges over the full real line. The measurable weight j satisfies |j(x) − 1| ≤ ε, which implies ε ≥ 0 by taking x = 0. The bound |φ(x) − φ(y) − (x − y)| ≤ ε|x − y| makes φ (1 + ε)-Lipschitz and hence measurable. The positive width keeps both denominators nonzero, and ε < 1 keeps the relative denominator bound positive.")),
                    Paragraph(Text(
                        "Both kernels are square integrable on the product of the two Lebesgue lines. The squared Hilbert–Schmidt norm of the difference of the associated integral operators is bounded by (2ε/(1 − ε))² times the squared Hilbert–Schmidt norm of the original operator. The difference of their positive Gram operators is trace class. When the deformed squared Hilbert–Schmidt norm is at most the original one, the trace norm is bounded by 4ε/(1 − ε) times the original squared Hilbert–Schmidt norm. In particular, the estimate applies with equal energies and ε ≤ 1/2.")),
                    Paragraph(Text(
                        "The reciprocal difference identity and the denominator lower bound give the pointwise relative error. For each input in the slab, the squared original kernel is a translated integrable Cauchy profile with the same full-line output integral. The input interval has finite measure. The pointwise bound controls the weighted kernel by this profile as well. Finite weighted kernel linearity identifies the operator of the difference kernel. Parseval transfers its squared error to the Hilbert–Schmidt norm. Expanding the difference of the two Grams into two products gives the trace-norm estimate by the Hilbert–Schmidt product inequality. The energy comparison bounds both square-root factors in the coefficient by the square root of the original energy.")),
                    Paragraph(Text("The book proof section From equal cells to the variable physical cells uses the width a = 1/2, the piecewise affine slope as j, and equality of factor energies. Its common scalar 1/√(2π) multiplies both energies and the Gram trace norm by 1/(2π). https://github.com/the-omega-institute/trureturing-books/issues/9998#issuecomment-7633126011"))),
                DescribeRole.Theorem))));
}
