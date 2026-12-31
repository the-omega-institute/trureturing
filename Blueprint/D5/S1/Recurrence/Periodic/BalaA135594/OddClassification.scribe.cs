using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Periodic.BalaA135594;
internal sealed class OddClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complete actual A135594 odd-modulus classification.",
        H("Bala A135594: complete odd-modulus period classification"),
        Blocks(
            Paragraph(Text("The actual normalized binomial transform has eventual totient period at every odd modulus. It is purely periodic from index one exactly when no prime square with prime congruent to one modulo four divides the modulus. The proof combines exact prime-power identities via prime-factorization divisibility; the previously verified all-bad-square obstruction supplies the converse. All endpoints direct Lean4.35 standard axioms.")),
            Describe.Lean(DescribeId.Create("zmod-eq-of-prime-power-reductions"),
                DeclarationHandle.Create(Prefix + "zmod_eq_of_prime_power_reductions"),
                H("zmod_eq_of_prime_power_reductions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact equality reconstruction from all prime-power divisors of the modulus."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("prime-power-multiple-period"),
                DeclarationHandle.Create(Prefix + "prime_power_multiple_period"),
                H("prime_power_multiple_period"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every multiple of a local prime-power totient period is a period under the appropriate onset or unit conditions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("odd-modulus-period-from-local"),
                DeclarationHandle.Create(Prefix + "odd_modulus_period_from_local"),
                H("odd_modulus_period_from_local"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Local prime-power period identities combine via factorization divisibility and totient divisibility."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bala-odd-modulus-eventual-period"),
                DeclarationHandle.Create(Prefix + "bala_odd_modulus_eventual_period"),
                H("bala_odd_modulus_eventual_period"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every odd modulus has eventual period its totient from at latest the index equal to the modulus; the local lemma gives the sharper prime-power onset condition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bad-odd"),
                DeclarationHandle.Create(Prefix + "BadOdd"),
                H("BadOdd"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Odd-modulus obstruction predicate: an odd prime congruent to one modulo four has its square dividing the modulus."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("bala-good-odd-modulus-pure"),
                DeclarationHandle.Create(Prefix + "bala_good_odd_modulus_pure"),
                H("bala_good_odd_modulus_pure"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every odd modulus free of bad prime squares has pure totient period from index one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bala-odd-modulus-pure-iff"),
                DeclarationHandle.Create(Prefix + "bala_odd_modulus_pure_iff"),
                H("bala_odd_modulus_pure_iff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Complete original odd-modulus classification: a positive pure period from index one exists if and only if no bad prime square divides the modulus."))), DescribeRole.Theorem)
        )));
}
