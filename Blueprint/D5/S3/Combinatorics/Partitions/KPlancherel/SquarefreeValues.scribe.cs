using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class SquarefreeValuesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/SquarefreeValues";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A squarefree exponent splits over disjoint sets in a product. Grouping factors by size gives the multinomial coefficient and hence multiplicativity after factorial normalization.", H("SquarefreeValues"), Blocks(
            Paragraph(Text("A squarefree exponent splits over disjoint sets in a product. Grouping factors by size gives the multinomial coefficient and hence multiplicativity after factorial normalization.")),
            Describe.Lean(DescribeId.Create("squarefreevalues-squarefree"),
                DeclarationHandle.Create(Module + ".squarefree"), H("squarefree"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def squarefree (S : Finset σ) : σ →₀ ℕ"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("squarefreevalues-hasvalue"),
                DeclarationHandle.Create(Module + ".HasValue"), H("HasValue"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def HasValue (p : MvPolynomial σ ℚ) (d : ℕ) (c : ℚ) : Prop"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("squarefreevalues-one"),
                DeclarationHandle.Create(Module + ".one"), H("one"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem HasValue.one : HasValue (1 : MvPolynomial σ ℚ) 0 1"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("squarefreevalues-mul"),
                DeclarationHandle.Create(Module + ".mul"), H("mul"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem HasValue.mul {p q : MvPolynomial σ ℚ} {a b : ℕ} {x y : ℚ} (hp : HasValue p a x) (hq : HasValue q b y) : HasValue (p * q) (a+b) (x*y)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("squarefreevalues-prod"),
                DeclarationHandle.Create(Module + ".prod"), H("prod"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem HasValue.prod {ι : Type*} (I : Finset ι) (p : ι → MvPolynomial σ ℚ) (d : ι → ℕ) (c : ι → ℚ) (h : ∀ i, HasValue (p i) (d i) (c i)) : HasValue (∏ i ∈ I, p i) (∑ i ∈ I, d i) (∏ i ∈ I, c i)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("squarefreevalues-hasvalue-hsymm"),
                DeclarationHandle.Create(Module + ".hasValue_hsymm"), H("hasValue_hsymm"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem hasValue_hsymm [Fintype σ] (n : ℕ) : HasValue (MvPolynomial.hsymm σ ℚ n) n ((n.factorial : ℚ)⁻¹)"))), DescribeRole.Theorem)), []));
}
