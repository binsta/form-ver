---------------------------- MODULE BroadcastStorage ----------------------------

EXTENDS TLC

CONSTANTS
    VAA

VARIABLES
    Broadcasted,     \* whether VAA is in gossip
    Stored,          \* whether VAA is persisted to DB
    Redeemed,        \* whether relayers redeemed on destination chain
    Crashed          \* whether node crashed / restarted

\*-----------------------------------------------------------------------------
\* INITIAL STATE
\*-----------------------------------------------------------------------------

Init ==
    /\ Broadcasted = FALSE
    /\ Stored = FALSE
    /\ Redeemed = FALSE
    /\ Crashed = FALSE

\*-----------------------------------------------------------------------------
\* OPERATIONS (from real system)
\*-----------------------------------------------------------------------------

Broadcast ==
    /\ ~Broadcasted
    /\ Broadcasted' = TRUE
    /\ UNCHANGED <<Stored, Redeemed, Crashed>>

Store ==
    /\ ~Stored
    /\ Stored' = TRUE
    /\ UNCHANGED <<Broadcasted, Redeemed, Crashed>>

StoreFails ==
    /\ ~Stored
    /\ Stored' = FALSE
    /\ UNCHANGED <<Broadcasted, Redeemed, Crashed>>

Crash ==
    /\ ~Crashed
    /\ Crashed' = TRUE
    /\ Stored' = FALSE
    /\ UNCHANGED <<Broadcasted, Redeemed>>

Restart ==
    /\ Crashed
    /\ Crashed' = FALSE
    /\ UNCHANGED <<Broadcasted, Stored, Redeemed>>

RedeemOnDestination ==
    /\ Broadcasted
    /\ Redeemed' = TRUE
    /\ UNCHANGED <<Broadcasted, Stored, Crashed>>

\*-----------------------------------------------------------------------------
\* SYSTEM BEHAVIOR
\*-----------------------------------------------------------------------------

Next ==
    \/ Broadcast
    \/ Store
    \/ StoreFails
    \/ Crash
    \/ Restart
    \/ RedeemOnDestination

Spec ==
    Init /\ [][Next]_<<Broadcasted, Stored, Redeemed, Crashed>>

\*-----------------------------------------------------------------------------
\* SAFETY INVARIANTS
\*-----------------------------------------------------------------------------

\* FUND SAFETY:
\* If destination redeem happens, system must have persisted VAA.
NoBroadcastWithoutStore ==
    Redeemed => Stored

\* Stronger condition:
\* Gossip must never be ahead of DB persistence
BroadcastImpliesStored ==
    Broadcasted => Stored

\* CRITICAL SAFETY PROPERTY
\* (exact condition describing your exploit)
CriticalFailure ==
    Broadcasted /\ ~Stored /\ Redeemed

Safety ==
    [](~CriticalFailure)

====