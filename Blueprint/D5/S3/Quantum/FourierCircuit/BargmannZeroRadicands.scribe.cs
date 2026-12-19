using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class BargmannZeroRadicandsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Born positivity and cyclic transport with vanishing unflipped imaginary coordinates.",
        H("Born positivity and cyclic transport with vanishing unflipped imaginary coordinates"),
        Blocks(
            Describe.Lean(DescribeId.Create("born-positive"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.born_positive"),
                H("Positive normalized Born coordinates under cyclic closure"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For u,v,w in the complex numbers satisfying the plus closure u conj(v)+v conj(w)+w conj(u)=0, with each squared norm at most one and the sum of squared norms equal to 3/2, every squared norm is positive. The proof applies the existing AdjacentBalancedSpokes positivity lemma in each cyclic order. The resulting transport products are all nonzero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("transport-factor-nonzero"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.transport_factor_nonzero"),
                H("Full transport factors are nonzero even when their imaginary parts vanish"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same normalized plus-closure hypotheses imply d(u,v,w)≠0 and hold in each cyclic order."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("singleton-flip-impossible"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.singleton_flip_impossible"),
                H("A nontrivial single conjugation cannot preserve the product"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For three complex factors A,B,C, assume Im A≠0 and B,C≠0. Then A B C cannot equal conj(A) B C. The latter two factors may be real."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("double-flip-equal-born"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.double_flip_equal_born"),
                H("A simultaneous double flip across the three cyclic sectors identifies the Born profiles"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For two such normalized complex triples, form d(u,v,w)=(u conj(v)) conj(v conj(w)) and its two cyclic rotations. Its real part is H of the three squared norms and its imaginary part stays constant under cyclic rotation. If each product of the two corresponding factors and its own unchanged nonzero full factor e_s is invariant under conjugating the first two, and the second triple’s first transport factor has nonzero imaginary part (which persists in both cyclic rotations), then the two ordered squared-norm triples agree. The third factor may have zero imaginary part."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("independent-even-flips-impossible"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.independent_even_flips_impossible"),
                H("All three even flip patterns cannot coexist throughout the cyclic coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use one positive normalized cyclic Born triple, its three fixed cyclic transport factors D, and two further arrays A and B. Every factor of D, A and B has a nonzero imaginary coordinate at every sector. If all three two-factor conjugations preserve the respective loop products at every cyclic coordinate, the real coordinates of D all vanish. Their sum equals minus one half the sum of pairwise Born products, which is strictly negative, giving a contradiction. The global square-class application still requires the sector-fixed group action and the identification of these algebraic factors with the physical transport loops."))), DescribeRole.Theorem))));
}
