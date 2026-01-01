---- MODULE WormholeVAAProcessor ----
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS
    GUARDIANS,
    MAX_QUORUM,
    GOSSIP_CAPACITY,
    MAX_VAAIDS,
    MAX_STEPS

ASSUME
    /\ Cardinality(GUARDIANS) = 19
    /\ MAX_QUORUM = 13
    /\ GOSSIP_CAPACITY = 5
    /\ MAX_VAAIDS = 3
    /\ MAX_STEPS = 30

VARIABLES
    vaaSequence,
    numSignatures,
    gossipChannel,
    memoryStorage,
    persistentDB,
    broadcastDone,
    storageDone,
    broadcastSuccessful,
    nodeState,
    step

vars == <<vaaSequence, numSignatures, gossipChannel, memoryStorage, 
          persistentDB, broadcastDone, storageDone, broadcastSuccessful, nodeState, step>>

\* ============================================================================
\* INITIAL STATE
\* ============================================================================

Init ==
    /\ vaaSequence = 1
    /\ numSignatures = [v \in 1..MAX_VAAIDS |-> 0]
    /\ gossipChannel = <<>>
    /\ memoryStorage = {}
    /\ persistentDB = {}
    /\ broadcastDone = {}
    /\ storageDone = {}
    /\ broadcastSuccessful = {}
    /\ nodeState = "running"
    /\ step = 0

\* ============================================================================
\* HELPER FUNCTIONS
\* ============================================================================

HasQuorum(vaa_id) ==
    vaa_id \in DOMAIN numSignatures /\ numSignatures[vaa_id] >= MAX_QUORUM

\* ============================================================================
\* ACTIONS
\* ============================================================================

\* Guardian signs a VAA
GuardianSign ==
    /\ step < MAX_STEPS
    /\ nodeState = "running"
    /\ vaaSequence <= MAX_VAAIDS
    /\ numSignatures[vaaSequence] < MAX_QUORUM
    /\ numSignatures' = [numSignatures EXCEPT ![vaaSequence] = numSignatures[vaaSequence] + 1]
    /\ UNCHANGED <<vaaSequence, gossipChannel, memoryStorage, 
                   persistentDB, broadcastDone, storageDone, 
                   broadcastSuccessful, nodeState>>
    /\ step' = step + 1

\* Move to next VAA after quorum
MoveToNextVAA ==
    /\ step < MAX_STEPS
    /\ nodeState = "running"
    /\ vaaSequence <= MAX_VAAIDS
    /\ HasQuorum(vaaSequence)
    /\ vaaSequence' = vaaSequence + 1
    /\ UNCHANGED <<numSignatures, gossipChannel, memoryStorage, 
                   persistentDB, broadcastDone, storageDone, 
                   broadcastSuccessful, nodeState, step>>

\* Broadcast - VULNERABLE (silent drop)
BroadcastVAAVulnerable ==
    /\ step < MAX_STEPS
    /\ nodeState = "running"
    /\ vaaSequence > 1
    /\ \E vaa_id \in 1..vaaSequence-1 :
        /\ vaa_id \notin broadcastDone
        /\ HasQuorum(vaa_id)
        /\ LET gossip_full == Len(gossipChannel) >= GOSSIP_CAPACITY
           IN /\ broadcastDone' = broadcastDone \cup {vaa_id}
              /\ IF gossip_full
                 THEN /\ gossipChannel' = gossipChannel
                      /\ broadcastSuccessful' = broadcastSuccessful
                 ELSE /\ gossipChannel' = Append(gossipChannel, vaa_id)
                      /\ broadcastSuccessful' = broadcastSuccessful \cup {vaa_id}
        /\ UNCHANGED <<vaaSequence, numSignatures, memoryStorage, 
                       persistentDB, storageDone, nodeState>>
    /\ step' = step + 1

\* Store - VULNERABLE (no DB)
StoreVAAVulnerable ==
    /\ step < MAX_STEPS
    /\ nodeState = "running"
    /\ vaaSequence > 1
    /\ \E vaa_id \in 1..vaaSequence-1 :
        /\ vaa_id \notin storageDone
        /\ HasQuorum(vaa_id)
        /\ memoryStorage' = memoryStorage \cup {vaa_id}
        /\ persistentDB' = persistentDB
        /\ storageDone' = storageDone \cup {vaa_id}
        /\ UNCHANGED <<vaaSequence, numSignatures, gossipChannel, 
                       broadcastDone, broadcastSuccessful, nodeState>>
    /\ step' = step + 1

\* Broadcast - CORRECT
BroadcastVAACorrect ==
    /\ step < MAX_STEPS
    /\ nodeState = "running"
    /\ vaaSequence > 1
    /\ \E vaa_id \in 1..vaaSequence-1 :
        /\ vaa_id \notin broadcastDone
        /\ HasQuorum(vaa_id)
        /\ LET gossip_full == Len(gossipChannel) >= GOSSIP_CAPACITY
           IN IF gossip_full
              THEN /\ gossipChannel' = gossipChannel
                   /\ broadcastSuccessful' = broadcastSuccessful
                   /\ broadcastDone' = broadcastDone
              ELSE /\ gossipChannel' = Append(gossipChannel, vaa_id)
                   /\ broadcastSuccessful' = broadcastSuccessful \cup {vaa_id}
                   /\ broadcastDone' = broadcastDone \cup {vaa_id}
        /\ UNCHANGED <<vaaSequence, numSignatures, memoryStorage, 
                       persistentDB, storageDone, nodeState>>
    /\ step' = step + 1

\* Store - CORRECT
StoreVAACorrect ==
    /\ step < MAX_STEPS
    /\ nodeState = "running"
    /\ vaaSequence > 1
    /\ \E vaa_id \in 1..vaaSequence-1 :
        /\ vaa_id \notin storageDone
        /\ HasQuorum(vaa_id)
        /\ persistentDB' = persistentDB \cup {vaa_id}
        /\ memoryStorage' = memoryStorage \cup {vaa_id}
        /\ storageDone' = storageDone \cup {vaa_id}
        /\ UNCHANGED <<vaaSequence, numSignatures, gossipChannel, 
                       broadcastDone, broadcastSuccessful, nodeState>>
    /\ step' = step + 1

\* Node crashes
NodeCrash ==
    /\ step < MAX_STEPS
    /\ nodeState = "running"
    /\ nodeState' = "crashed"
    /\ memoryStorage' = {}
    /\ step' = step + 1
    /\ UNCHANGED <<vaaSequence, numSignatures, gossipChannel, 
                   persistentDB, broadcastDone, storageDone, 
                   broadcastSuccessful>>

\* Node recovers
NodeRecover ==
    /\ step < MAX_STEPS
    /\ nodeState = "crashed"
    /\ nodeState' = "running"
    /\ memoryStorage' = persistentDB
    /\ step' = step + 1
    /\ UNCHANGED <<vaaSequence, numSignatures, gossipChannel, 
                   persistentDB, broadcastDone, storageDone, 
                   broadcastSuccessful>>

\* ============================================================================
\* SPECIFICATIONS
\* ============================================================================

SpecVulnerable ==
    \/ GuardianSign
    \/ MoveToNextVAA
    \/ BroadcastVAAVulnerable
    \/ StoreVAAVulnerable
    \/ NodeCrash
    \/ NodeRecover

SpecCorrect ==
    \/ GuardianSign
    \/ MoveToNextVAA
    \/ BroadcastVAACorrect
    \/ StoreVAACorrect
    \/ NodeCrash
    \/ NodeRecover

Next ==
    \/ SpecCorrect
    \/ SpecVulnerable
    

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

\* ============================================================================
\* INVARIANTS
\* ============================================================================

InvariantBroadcastConsistency ==
    \A vaa_id \in broadcastDone :
        vaa_id \in broadcastSuccessful

InvariantPersistenceAfterCrash ==
    (nodeState = "crashed") => (persistentDB # {})

InvariantMemoryDatabaseConsistency ==
    memoryStorage \subseteq persistentDB

InvariantQuorumVAARecovery ==
    \A vaa_id \in broadcastDone :
        vaa_id \in broadcastSuccessful \/ vaa_id \in persistentDB

InvariantCrashRecoveryConsistency ==
    (nodeState = "running") => (memoryStorage = persistentDB)

InvariantStorageFirstOrder ==
    \A vaa_id \in storageDone :
        vaa_id \in persistentDB

InvariantBroadcastReliability ==
    broadcastDone \subseteq broadcastSuccessful

InvariantDataDurability ==
    \A vaa_id \in broadcastDone :
        (nodeState = "crashed") => (vaa_id \in persistentDB)

\* ============================================================================
\* LIVENESS
\* ============================================================================

LivenessEventualPersistence ==
    <>[](vaaSequence > MAX_VAAIDS => persistentDB # {})

LivenessEventualBroadcast ==
    <>[](vaaSequence > MAX_VAAIDS => broadcastSuccessful # {})

LivenessCrashRecovery ==
    <>[]((nodeState = "crashed") ~> (nodeState = "running"))

LivenessTermination ==
    <>(step > MAX_STEPS - 2)

====
