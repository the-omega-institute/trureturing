using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups;

internal sealed class LateEulerZeroBlocksDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Arbitrarily late degree-length blocks of zero Euler exponents constrain the inverse-root modes.", H("Late Euler zero blocks and the inverse-root power sums"), Blocks(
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
                Blocks(Paragraph(Text("Let distinct complex modes with positive multiplicities give the divisor ghosts of an integer sequence. At a zero exponent, Möbius inversion restricts the ghost estimate to proper divisors. If the maximal modulus R exceeded one, the moments on every sufficiently late zero window normalized by R^N would tend to zero. Invert the fixed Vandermonde map on the distinct modes to contradict the positive norm of the maximal mode."))),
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
                Blocks(Paragraph(Text("Blocks of length the total multiplicity force the integer exponents to vanish for n greater than four times the square of that multiplicity."))),
                DescribeRole.Theorem)), []));
}
