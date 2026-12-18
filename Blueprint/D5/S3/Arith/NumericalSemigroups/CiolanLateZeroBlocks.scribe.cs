using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups;

internal sealed class CiolanLateZeroBlocksDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Arbitrarily late zero blocks of distinct inverse-root length imply cyclotomic factorization for numerical semigroups.", H("Late zero blocks imply cyclotomicity"), Blocks(
            Describe.Lean(DescribeId.Create("ciolan-2021-cyclotomic-exponent-zero-blocks-eulerexponent"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.eulerExponent"),
                H("eulerExponent"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("The exponent of 1-X^n for n>0 is the opposite of ledger entry n-1."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ciolan-2021-cyclotomic-exponent-zero-blocks-distinct-inverse-root-count"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.distinctInverseRootCount"),
                H("distinctInverseRootCount"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("Count the distinct roots of the reverse polynomial after mapping its coefficients to ℂ. For constant coefficient one, these are the inverse roots."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ciolan-2021-cyclotomic-exponent-zero-blocks-distinct-inverse-root-count-le-natdegree"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.distinctInverseRootCount_le_natDegree"),
                H("distinctInverseRootCount_le_natDegree"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("The multiset of roots bounds the distinct root count. Its size is bounded by the degree of the reverse, which is at most the original degree."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ciolan-2021-cyclotomic-exponent-zero-blocks-polynomial-exponent-eq-zero-of-distinct-inverse-root-blocks"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.polynomial_exponent_eq_zero_of_distinct_inverse_root_blocks"),
                H("polynomial_exponent_eq_zero_of_distinct_inverse_root_blocks"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("The represented constant coefficient is one. The inverse-root power sums are the divisor ghosts by Möbius inversion of Ciolan et al., Lemma 3.5, equation (16), p. 10. The Vandermonde argument uses late blocks of length r, the distinct inverse-root count. If d is the polynomial degree and τ(n) counts the positive divisors of n, then d τ(n)<n forces e_n=0."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ciolan-2021-cyclotomic-exponent-zero-blocks-polynomial-exponent-eq-zero-of-late-zero-blocks"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.polynomial_exponent_eq_zero_of_late_zero_blocks"),
                H("polynomial_exponent_eq_zero_of_late_zero_blocks"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("Truncate each degree-length window to its first r entries and apply the distinct inverse-root theorem with the uniform divisor bound. Here r≤d and the cutoff is e_n=0 for n>4d²."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ciolan-2021-cyclotomic-exponent-zero-blocks-late-zero-blocks-natdegree-iff-finite-euler-ledger"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.lateZeroBlocks_natDegree_iff_finite_euler_ledger"),
                H("lateZeroBlocks_natDegree_iff_finite_euler_ledger"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("For a polynomial with a represented ledger, the degree-length condition gives a zero tail by the uniform cutoff. A zero tail gives late blocks of every fixed length by taking the start beyond that tail boundary."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ciolan-2021-cyclotomic-exponent-zero-blocks-cyclotomic-of-distinct-inverse-root-blocks"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.cyclotomic_of_distinct_inverse_root_blocks"),
                H("cyclotomic_of_distinct_inverse_root_blocks"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("For an additive submonoid and any cutoff, late blocks of distinct inverse-root length force the represented finite-gap polynomial to be an actual cyclotomic product. The degree-squared bound makes the ledger finite. Evaluation at one is one, so the finite-ledger factorization applies. The degree-zero polynomial gives an empty product."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ciolan-2021-cyclotomic-exponent-zero-blocks-cyclotomic-of-late-zero-blocks"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.cyclotomic_of_late_zero_blocks"),
                H("cyclotomic_of_late_zero_blocks"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("The degree-length result is a direct specialization of the distinct inverse-root criterion. For a conductor cutoff, coe_semigroupPolynomial identifies the finite-gap polynomial with (1−X) times the Hilbert series, giving the original sufficient condition for numerical semigroups. The degree-zero polynomial one gives the empty product. For numerical semigroups, Ciolan et al., Proposition 2.4 supplies the implication from a cyclotomic product to finite exponent support. Priority for the precise late-window criterion remains open."))),
                DescribeRole.Theorem)),
        [DocumentEdge.NarrativeReference.ToDocument(
            GidRef.Create("D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial"))]));
}
