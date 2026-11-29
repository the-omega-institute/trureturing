using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class IntegerGramUnitFidelityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much can two unit-reading rows differ under integer Gram tests?",
        H("Bounded integer Gram weights at unit fidelity"),
        Blocks(
            Describe.Lean(DescribeId.Create("integer-gram-reading-region"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/IntegerGramUnitFidelity.integer_gram_nonneg_iff"),
                H("The complete region for two specified readings"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a positive integer B and two readings a and b in a linearly ordered commutative ring with strictly ordered multiplication. "
                        + "The symmetric three-point table has unit diagonal and first mutual "
                        + "reading one. Put x = max(a,b), y = min(a,b), and d = x − y. All integer "
                        + "weights with coordinate magnitudes at most B pass the Gram test exactly "
                        + "when 2 B d ≤ 1, B d ≤ 1 − y and B d ≤ 1 + x. These three inequalities "
                        + "themselves force both readings to lie between −1 and 1.")),
                    Paragraph(Text("In decreasing reading order, the vectors (−B,B,1), "
                        + "(−B,B−1,1) and (1−B,B,1) expose the three boundaries. Conversely take "
                        + "r nonnegative by simultaneous negation, and let m = p + q. At r = 0 "
                        + "the form is a square. If m = 0 and r ≥ 1, the first bound suffices. "
                        + "At m = −n < 0, write the mixed reading as m y + p d. The remaining "
                        + "terms are (n−r)² + 2rn(1−y). At m > 0 use m x − q d, with "
                        + "(m−r)² + 2rm(1+x) remaining. The corresponding facet covers the "
                        + "maximum possible loss 2rBd in each case.")),
                    Paragraph(Text("The positive-cap hypothesis admits the three integer probes. "
                        + "For B = 0 every reading pair passes at the zero vector, including "
                        + "a = b = 2, which violates the second facet. Over the rationals at B = 2 the pairs "
                        + "(3/8,0), (1,3/4), and (−3/4,−1) violate only the first, second, and "
                        + "third facet respectively. In Omega Math chapter 1 section 1.3 the "
                        + "third facet follows from nonnegative physical readings and the first facet. "
                        + "The estimates use only ordered-ring inequalities and the discreteness of the integer weights."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("attainable-integer-gram-gap"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/IntegerGramUnitFidelity.exists_integer_gram_gap_iff"),
                H("Gaps admitted by nonnegative unit readings"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let d belong to the same ordered ring. At positive integer cap B there exists "
                        + "a pair of nonnegative unit-interval readings with absolute gap d "
                        + "that passes every test exactly when 0 ≤ d and 2 B d ≤ 1. The first "
                        + "facet bounds the gap; choosing a = d and b = 0 realizes it. At B = 0 "
                        + "the inequality would admit d = 2, which unit-interval readings cannot "
                        + "realize. For rational readings Chapter 1 section 1.3 uses the attained endpoint to quantify "
                        + "finite resolution and the fixed-pair result to distinguish two pairs "
                        + "with identical gaps. "
                        + "Both bounds can therefore be tested on finite measurement examples."))),
                DescribeRole.Theorem)),
        []));
}
