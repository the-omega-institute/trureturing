using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class Tame4051Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact ternary anchor in the tame golden comparison",
        H("Exact ternary anchor in the tame golden comparison"), Blocks(
            Describe.Lean(DescribeId.Create("tame-4051-anchor-order"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/Tame4051.exact_marked_prime_order"),
                H("The marked prime with the certified residues has class order exactly three"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal mate quotient rejects the numerator, and the norm certificate forces exactly three copies of the marked prime in the principal ideal. In the actual ideal class group, an absolute norm three would give a cube equal to three modulo 4051, contradicting the Fermat residue computation. The theorem consumes the concrete split of the ideal over three, the two residue quotient hypotheses, and the determinant coordinate presentation of the norm. The identification of these hypotheses with the explicit cubic number field is written. This is a tame arithmetic comparison, not a Wall–Sun–Sun prime."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tame-4051-class-mate"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/Tame4051.cubic_mate_agrees"),
                H("The mate class equals the square of the marked class"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two primes have a principal product. For a marked class of exact order three, its inverse equals its square in the actual ideal class group, so the degree-weighted mate discrepancy vanishes."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tame-4051-factor-multiplicity"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/Tame4051.exact_anchor_multiplicities"),
                H("The principal ideal has precisely three marked prime factors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Unique factorization of ideals makes the normalized prime multiset a triple repetition of the marked prime; no other factor survives the split and residue conditions."))), DescribeRole.Theorem))));
}
