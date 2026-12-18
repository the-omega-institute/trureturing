using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups;

internal sealed class CiolanLateZeroBlocksDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Arbitrarily late degree-length zero blocks imply cyclotomic factorization for numerical semigroups.", H("Degree-length late zero blocks imply cyclotomicity"), Blocks(
            Describe.Lean(DescribeId.Create("ciolan-2021-cyclotomic-exponent-zero-blocks-eulerexponent"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.eulerExponent"),
                H("eulerExponent"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("The exponent of 1-X^n for n>0 is the opposite of ledger entry n-1."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ciolan-2021-cyclotomic-exponent-zero-blocks-polynomial-exponent-eq-zero-of-late-zero-blocks"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.polynomial_exponent_eq_zero_of_late_zero_blocks"),
                H("polynomial_exponent_eq_zero_of_late_zero_blocks"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("The Euler representation at cutoff zero forces the polynomial’s constant coefficient to be one. Factor the resulting monic reverse over ℂ retaining all root multiplicities. The negative formal logarithmic derivative identifies the inverse-root moments with the Euler ghosts. The r distinct inverse roots have positive multiplicities summing to the degree d. Thus r≤d, and truncating each degree-length block to its first r entries supplies the hypothesis of the distinct-mode theorem. The full multiplicity d gives e_n=0 for n>4d²."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ciolan-2021-cyclotomic-exponent-zero-blocks-cyclotomic-of-late-zero-blocks"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.cyclotomic_of_late_zero_blocks"),
                H("cyclotomic_of_late_zero_blocks"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("For an additive submonoid and a cutoff, let d be the degree of the finite-gap polynomial. If there are d consecutive zero exponents beyond every bound, this polynomial equals a finite product of positive integral powers of cyclotomic polynomials. A conductor cutoff gives the semigroup polynomial. This includes the degree-zero polynomial one and its empty product. Finite support implies late blocks of every fixed length. Priority for the precise degree-length criterion remains open."))),
                DescribeRole.Theorem)),
        [DocumentEdge.NarrativeReference.ToDocument(
            GidRef.Create("D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial"))]));
}
