using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups;

internal sealed class LateEulerZeroBlocksDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Arbitrarily late zero blocks of length r constrain r distinct inverse-root modes.", H("Late Euler zero blocks and the inverse-root power sums"), Blocks(
            Describe.Lean(DescribeId.Create("lateeulerzeroblocks-moments"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.moments"),
                H("moments"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("The nth moment is the sum of the nth powers of the modes weighted by their natural multiplicities."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("lateeulerzeroblocks-latezeroblocks"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.LateZeroBlocks"),
                H("LateZeroBlocks"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("For every bound B there is a start N ≥ max(1,B) at which all entries with offsets j<d vanish."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("lateeulerzeroblocks-norm-modes-le-one-of-late-zero-blocks"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.norm_modes_le_one_of_late_zero_blocks"),
                H("norm_modes_le_one_of_late_zero_blocks"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("Let r distinct complex modes with positive multiplicities give the divisor ghosts of an integer sequence. Assume arbitrarily late blocks of r consecutive zeros. At each zero exponent, Möbius inversion restricts the ghost estimate to proper divisors. If the maximal modulus R exceeded one, the r moments at offsets j<r normalized by R^N would tend to zero along the late blocks. Invert the fixed Vandermonde map on those r readings to contradict the positive norm of the maximal mode. For r=0 there are no modes to bound."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("lateeulerzeroblocks-exponent-eq-zero-of-bounded-moments"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_bounded_moments"),
                H("exponent_eq_zero_of_bounded_moments"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/byszewskigraffward2021doldsequences")),
                Blocks(Paragraph(Text("For bounded divisor ghosts with |a_n|≤d, the Möbius sum for n e_n is at most 2d√n in norm. Integrality yields e_n=0 for n>4d². This is the bounded-to-finite-support argument of Byszewski–Graff–Ward, Lemma 2.8, credited to Babenko and Bogatyĭ, with an explicit divisor-pair bound."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("lateeulerzeroblocks-exponent-eq-zero-of-late-zero-blocks"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_late_zero_blocks"),
                H("exponent_eq_zero_of_late_zero_blocks"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("Let r be the number of distinct modes and d the sum of their positive multiplicities. Late zero blocks of length r give the mode bound, hence all positive-index moments have norm at most d. The bounded-moments estimate gives e_n=0 for n>4d²."))),
                DescribeRole.Theorem)), []));
}
